import Mathlib

/-!
# Refutation of YTA-0005 (Sum-Free & 3-GP-Free Density Conjecture)

We prove that if `f n` is the maximum cardinality of a subset `A ⊆ {1, ..., n}`
containing neither a Schur triple (`x + y = z`) nor a non-trivial 3-term geometric
progression (`x < y < z` with `x * z = y ^ 2`), then:

1. `f n / n ≥ 429 / 1000` for all `n ≥ 10 ^ 12` (via the lacunary square-part
   construction `A_n(D_8)` with `D_8 = {1, 2, 3, 5, 8, 12, 17, 25}`), and
2. for every set `B ⊆ ℕ` avoiding `(m, 2m, 4m)`, its upper density is at most `6 / 7`,
   so `|B ∩ {1, ..., n}| / (2 * n) ≤ 3 / 7 + o(1)`.

Since `3 / 7 < 429 / 1000`, even if `lim_{n → ∞} f n / n` exists, it is strictly
greater than `(1 / 2) * c_GP` under every standard definition of `c_GP`.
-/

namespace YTA0005

/-! ## Section 1: Decidable Combinatorial Setup -/

/-- The 8-element lacunary set `D_8` satisfying `2 * a^2 ≤ b^2` for all `a < b`. -/
def D8 : Finset ℕ := {1, 2, 3, 5, 8, 12, 17, 25}

/-- `IsLacunary D` asserts that every element is positive and `2 * a^2 ≤ b^2` for `a < b`. -/
def IsLacunary (D : Finset ℕ) : Prop :=
  (∀ d ∈ D, 0 < d) ∧ (∀ a ∈ D, ∀ b ∈ D, a < b → 2 * a ^ 2 ≤ b ^ 2)

lemma isLacunary_D8 : IsLacunary D8 := by
  unfold IsLacunary D8
  decide

private lemma card_D8 : D8.card = 8 := by decide

private def res30 : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

private lemma card_res30 : res30.card = 8 := by decide

/-- Not divisible by `4, 9, 25, 49`. -/
def isGood4 (m : ℕ) : Prop :=
  ¬(4 ∣ m) ∧ ¬(9 ∣ m) ∧ ¬(25 ∣ m) ∧ ¬(49 ∣ m)

/-- Not divisible by `2, 3, 5`. -/
def isCoprime30 (k : ℕ) : Prop :=
  ¬(2 ∣ k) ∧ ¬(3 ∣ k) ∧ ¬(5 ∣ k)

private lemma mod30_mem_res30 {k : ℕ} (hk : isCoprime30 k) : k % 30 ∈ res30 := by
  rcases hk with ⟨h2, h3, h5⟩
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3 h5
  have hlt : k % 30 < 30 := Nat.mod_lt k (by norm_num)
  have h2' : (k % 30) % 2 ≠ 0 := by omega
  have h3' : (k % 30) % 3 ≠ 0 := by omega
  have h5' : (k % 30) % 5 ≠ 0 := by omega
  generalize k % 30 = r at hlt h2' h3' h5' ⊢
  interval_cases r <;> simp_all [res30]

private lemma coprime_4_9 : Nat.Coprime 4 9 := by decide
private lemma coprime_4_25 : Nat.Coprime 4 25 := by decide
private lemma coprime_4_49 : Nat.Coprime 4 49 := by decide
private lemma coprime_9_25 : Nat.Coprime 9 25 := by decide
private lemma coprime_9_49 : Nat.Coprime 9 49 := by decide
private lemma coprime_25_49 : Nat.Coprime 25 49 := by decide
private lemma coprime_36_25 : Nat.Coprime 36 25 := by decide
private lemma coprime_36_49 : Nat.Coprime 36 49 := by decide
private lemma coprime_100_49 : Nat.Coprime 100 49 := by decide
private lemma coprime_225_49 : Nat.Coprime 225 49 := by decide
private lemma coprime_900_49 : Nat.Coprime 900 49 := by decide

/-! ## Section 2: Problem Statement & Construction -/

noncomputable section
open Classical

/-- A finite set of natural numbers is sum-free if it contains no `x + y = z`. -/
def IsSumFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A

/-- A finite set of natural numbers is 3-GP-free if it contains no `x < y < z` with `x * z = y^2`. -/
def IsThreeGPFree (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → x * z ≠ y ^ 2

/-- Admissibility for YTA-0005 inside `{1, ..., n}`. -/
def IsAdmissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ IsSumFree A ∧ IsThreeGPFree A

/-- `f n` is the maximum size of a sum-free and 3-GP-free subset of `{1, ..., n}`. -/
def f (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun A => IsSumFree A ∧ IsThreeGPFree A)).sup Finset.card

lemma card_le_f {n : ℕ} {A : Finset ℕ} (hA : IsAdmissible n A) : A.card ≤ f n := by
  unfold f
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hA.1, hA.2.1, hA.2.2⟩

/-- The fiber of elements `s * d^2 ∈ (n / 2, n]` with `s` squarefree. -/
def fiber (n d : ℕ) : Finset ℕ :=
  ((Finset.Ioc ((n / 2) / d ^ 2) (n / d ^ 2)).filter Squarefree).image (fun s => s * d ^ 2)

/-- The explicit lacunary construction `A_n(D)`. -/
def A_set (D : Finset ℕ) (n : ℕ) : Finset ℕ :=
  D.biUnion (fiber n)

/-! ## Section 3: Core Squarefree & Admissibility Lemmas -/

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] [DecidablePred (fun x => ¬P x)] :
    (s.filter P).card + (s.filter (fun x => ¬P x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2

private lemma sqfree_ne_zero {n : ℕ} (h : Squarefree n) : n ≠ 0 := by
  intro h0
  subst h0
  have h2 : IsUnit (2 : ℕ) := h 2 (dvd_zero _)
  rw [Nat.isUnit_iff] at h2
  omega

private lemma sqfree_of_dvd {a b : ℕ} (hb : Squarefree b) (hab : a ∣ b) : Squarefree a :=
  fun x hx => hb x (dvd_trans hx hab)

/-- If `s₁, s₂` are squarefree and `s₁ * s₂ = k ^ 2`, then `s₁ = s₂`. -/
lemma sqfree_eq_of_mul_eq_sq :
    ∀ s₁ s₂ k : ℕ, Squarefree s₁ → Squarefree s₂ → s₁ * s₂ = k ^ 2 → s₁ = s₂ := by
  intro s₁
  induction s₁ using Nat.strong_induction_on with
  | _ s₁ ih =>
    intro s₂ k hs₁ hs₂ hmul
    by_cases h1 : s₁ = 1
    · subst h1
      simp only [one_mul, sq] at hmul
      have hk : IsUnit k := hs₂ k (hmul ▸ dvd_refl _)
      rw [Nat.isUnit_iff] at hk
      subst hk
      omega
    · obtain ⟨p, hp, hps₁⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨s₁', rfl⟩ := hps₁
      have hp_dvd_k2 : p ∣ k * k := by
        rw [← sq, ← hmul]
        exact dvd_mul_of_dvd_left (dvd_mul_right p s₁') s₂
      have hp_dvd_k : p ∣ k := by
        rcases hp.dvd_mul.mp hp_dvd_k2 with h | h <;> exact h
      obtain ⟨k', rfl⟩ := hp_dvd_k
      have hmul' : s₁' * s₂ = p * k' ^ 2 := by
        have hstep : p * (s₁' * s₂) = p * (p * k' ^ 2) := by
          calc p * (s₁' * s₂) = (p * s₁') * s₂ := by ring
            _ = (p * k') ^ 2 := hmul
            _ = p * (p * k' ^ 2) := by ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos hstep
      have hp_dvd_prod : p ∣ s₁' * s₂ := ⟨k' ^ 2, hmul'⟩
      have hp_dvd_s₂ : p ∣ s₂ := by
        rcases hp.dvd_mul.mp hp_dvd_prod with hps₁' | hps₂
        · exfalso
          have hpp : p * p ∣ p * s₁' := mul_dvd_mul_left p hps₁'
          have hp_unit : p = 1 := Nat.isUnit_iff.mp (hs₁ p hpp)
          have hp2 : 2 ≤ p := hp.two_le
          omega
        · exact hps₂
      obtain ⟨s₂', rfl⟩ := hp_dvd_s₂
      have hmul'' : s₁' * s₂' = k' ^ 2 := by
        have hstep : p * (s₁' * s₂') = p * k' ^ 2 := by
          calc p * (s₁' * s₂') = s₁' * (p * s₂') := by ring
            _ = p * k' ^ 2 := hmul'
        exact Nat.eq_of_mul_eq_mul_left hp.pos hstep
      have hs₁' : Squarefree s₁' := sqfree_of_dvd hs₁ (dvd_mul_left s₁' p)
      have hs₂' : Squarefree s₂' := sqfree_of_dvd hs₂ (dvd_mul_left s₂' p)
      have hs₁'_pos : 0 < s₁' := Nat.pos_of_ne_zero (sqfree_ne_zero hs₁')
      have hlt : s₁' < p * s₁' := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have heq : s₁' = s₂' := ih s₁' hlt s₂' k' hs₁' hs₂' hmul''
      rw [heq]

/-- If `s₁, s₂` are squarefree, `0 < c`, and `s₁ * s₂ * c^2 = y^2`, then `s₁ = s₂`. -/
lemma sqfree_eq_of_mul_sq_eq_sq {s₁ s₂ c y : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hc : 0 < c)
    (h : s₁ * s₂ * c ^ 2 = y ^ 2) : s₁ = s₂ := by
  have hc2_dvd : c ^ 2 ∣ y ^ 2 := ⟨s₁ * s₂, by linarith⟩
  have hc_dvd : c ∣ y := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hc2_dvd
  obtain ⟨k, rfl⟩ := hc_dvd
  have hmul : s₁ * s₂ = k ^ 2 := by
    have hc2_pos : 0 < c ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_right hc2_pos
    calc s₁ * s₂ * c ^ 2 = (c * k) ^ 2 := h
      _ = k ^ 2 * c ^ 2 := by ring
  exact sqfree_eq_of_mul_eq_sq s₁ s₂ k hs₁ hs₂ hmul

private lemma div_lt_iff_lt_mul' {a b s : ℕ} (hb : 0 < b) : a / b < s ↔ a < s * b := by
  rw [← not_le, ← not_le, Nat.le_div_iff_mul_le hb]

lemma mem_fiber_bounds {n d x : ℕ} (hd : 0 < d) (hx : x ∈ fiber n d) :
    n / 2 < x ∧ x ≤ n := by
  simp only [fiber, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hx
  rcases hx with ⟨s, ⟨⟨hlt, hle⟩, _⟩, rfl⟩
  have hd2 : 0 < d ^ 2 := by positivity
  exact ⟨(div_lt_iff_lt_mul' hd2).mp hlt, (Nat.le_div_iff_mul_le hd2).mp hle⟩

lemma A_set_admissible {D : Finset ℕ} (hD : IsLacunary D) (n : ℕ) :
    IsAdmissible n (A_set D n) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Subset of {1, ..., n}
    intro x hx
    simp only [A_set, Finset.mem_biUnion] at hx
    rcases hx with ⟨d, hd, hxf⟩
    have ⟨hgt, hle⟩ := mem_fiber_bounds (hD.1 d hd) hxf
    simp only [Finset.mem_Icc]
    omega
  · -- Sum-free
    intro x hx y hy hxy
    simp only [A_set, Finset.mem_biUnion] at hx hy hxy
    rcases hx with ⟨dx, hdx, hxf⟩
    rcases hy with ⟨dy, hdy, hyf⟩
    rcases hxy with ⟨dz, hdz, hzf⟩
    have ⟨hx1, _⟩ := mem_fiber_bounds (hD.1 dx hdx) hxf
    have ⟨hy1, _⟩ := mem_fiber_bounds (hD.1 dy hdy) hyf
    have ⟨_, hz2⟩ := mem_fiber_bounds (hD.1 dz hdz) hzf
    omega
  · -- 3-GP-free
    intro x hx y _ z hz hxy hyz hgp
    simp only [A_set, Finset.mem_biUnion] at hx hz
    rcases hx with ⟨a, ha, hxf⟩
    rcases hz with ⟨b, hb, hzf⟩
    have ha0 : 0 < a := hD.1 a ha
    have hb0 : 0 < b := hD.1 b hb
    have ⟨hx_gt, _⟩ := mem_fiber_bounds ha0 hxf
    have ⟨_, hz_le⟩ := mem_fiber_bounds hb0 hzf
    simp only [fiber, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hxf hzf
    rcases hxf with ⟨s₁, ⟨_, hs₁⟩, rfl⟩
    rcases hzf with ⟨s₂, ⟨_, hs₂⟩, rfl⟩
    have hsq : s₁ * s₂ * (a * b) ^ 2 = y ^ 2 := by
      calc s₁ * s₂ * (a * b) ^ 2 = (s₁ * a ^ 2) * (s₂ * b ^ 2) := by ring
        _ = y ^ 2 := hgp
    have hs_eq : s₁ = s₂ := sqfree_eq_of_mul_sq_eq_sq hs₁ hs₂ (Nat.mul_pos ha0 hb0) hsq
    subst hs_eq
    have hxz : s₁ * a ^ 2 < s₁ * b ^ 2 := lt_trans hxy hyz
    have ha2b2 : a ^ 2 < b ^ 2 := lt_of_mul_lt_mul_left hxz (Nat.zero_le s₁)
    have hab : a < b := by nlinarith
    have hgap : 2 * a ^ 2 ≤ b ^ 2 := hD.2 a ha b hb hab
    have h2x_le_z : 2 * (s₁ * a ^ 2) ≤ s₁ * b ^ 2 := by
      calc 2 * (s₁ * a ^ 2) = s₁ * (2 * a ^ 2) := by ring
        _ ≤ s₁ * b ^ 2 := Nat.mul_le_mul_left s₁ hgap
    omega

lemma fibers_pairwiseDisjoint {D : Finset ℕ} (hD : IsLacunary D) (n : ℕ) :
    (D : Set ℕ).PairwiseDisjoint (fiber n) := by
  intro d₁ hd₁ d₂ hd₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [fiber, Finset.mem_image, Finset.mem_filter] at hx₁ hx₂
  rcases hx₁ with ⟨s₁, ⟨_, hs₁⟩, rfl⟩
  rcases hx₂ with ⟨s₂, ⟨_, hs₂⟩, heq⟩
  have hd₁0 : 0 < d₁ := hD.1 d₁ hd₁
  have hsq : s₁ * s₂ * d₁ ^ 2 = (s₂ * d₂) ^ 2 := by
    calc s₁ * s₂ * d₁ ^ 2 = s₂ * (s₁ * d₁ ^ 2) := by ring
      _ = s₂ * (s₂ * d₂ ^ 2) := by rw [← heq]
      _ = (s₂ * d₂) ^ 2 := by ring
  have hs_eq : s₁ = s₂ := sqfree_eq_of_mul_sq_eq_sq hs₁ hs₂ hd₁0 hsq
  subst hs_eq
  have hs_pos : 0 < s₁ := Nat.pos_of_ne_zero (sqfree_ne_zero hs₁)
  have hd_sq : d₁ ^ 2 = d₂ ^ 2 := Nat.eq_of_mul_eq_mul_left hs_pos heq.symm
  have hd_eq : d₁ = d₂ := by nlinarith
  exact hne hd_eq

lemma card_A_set_eq_sum {D : Finset ℕ} (hD : IsLacunary D) (n : ℕ) :
    (A_set D n).card =
      ∑ d ∈ D, ((Finset.Ioc ((n / 2) / d ^ 2) (n / d ^ 2)).filter Squarefree).card := by
  rw [A_set, Finset.card_biUnion (fibers_pairwiseDisjoint hD n)]
  apply Finset.sum_congr rfl
  intro d hd
  have hd2 : 0 < d ^ 2 := by have := hD.1 d hd; positivity
  exact Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd2 h)

/-! ## Section 4: 16-Term Inclusion-Exclusion on `Ioc a b` -/

private def ind (P : Prop) : ℤ := if P then 1 else 0

private lemma sum_ind_eq_card (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ m ∈ s, ind (P m) = ((s.filter P).card : ℤ) := by
  have h : ∑ m ∈ s, ind (P m) = ∑ m ∈ s, (if P m then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : P m <;> simp [ind, hm]
  rw [h]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]

private lemma card_multiples_Ioc (a b d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc a b).filter (fun m => d ∣ m)).card = b / d - a / d := by
  have hbij :
      (Finset.Ioc a b).filter (fun m => d ∣ m) =
        (Finset.Ioc (a / d) (b / d)).image (fun k => k * d) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨ham, hmb⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, by ring⟩
      · rw [div_lt_iff_lt_mul' hd]; linarith
      · rw [Nat.le_div_iff_mul_le hd]; linarith
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨⟨(div_lt_iff_lt_mul' hd).mp hk1, (Nat.le_div_iff_mul_le hd).mp hk2⟩,
             dvd_mul_left d k⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h),
      Nat.card_Ioc]

private lemma sum_ind_dvd_Ioc (a b d : ℕ) (hd : 0 < d) :
    ∑ m ∈ Finset.Ioc a b, ind (d ∣ m) = ((b / d - a / d : ℕ) : ℤ) := by
  rw [sum_ind_eq_card (P := fun m => d ∣ m)]
  exact_mod_cast card_multiples_Ioc a b d hd

private lemma dvd_mul_iff_of_coprime {a b m : ℕ} (h : Nat.Coprime a b) :
    a * b ∣ m ↔ a ∣ m ∧ b ∣ m :=
  ⟨fun h' => ⟨dvd_of_mul_right_dvd h', dvd_of_mul_left_dvd h'⟩,
   fun ⟨ha, hb⟩ => h.mul_dvd_of_dvd_of_dvd ha hb⟩

private lemma ind_mul_of_coprime {a b m : ℕ} (h : Nat.Coprime a b) :
    ind (a ∣ m) * ind (b ∣ m) = ind (a * b ∣ m) := by
  by_cases ha : a ∣ m <;> by_cases hb : b ∣ m <;>
    simp [ind, dvd_mul_iff_of_coprime h, ha, hb]

private lemma ind_isGood4_expand (m : ℕ) :
    ind (isGood4 m) =
      1 - ind (4 ∣ m) - ind (9 ∣ m) - ind (25 ∣ m) - ind (49 ∣ m)
      + ind (36 ∣ m) + ind (100 ∣ m) + ind (196 ∣ m)
      + ind (225 ∣ m) + ind (441 ∣ m) + ind (1225 ∣ m)
      - ind (900 ∣ m) - ind (1764 ∣ m) - ind (4900 ∣ m) - ind (11025 ∣ m)
      + ind (44100 ∣ m) := by
  have hprod :
      ind (isGood4 m) =
        (1 - ind (4 ∣ m)) * (1 - ind (9 ∣ m)) * (1 - ind (25 ∣ m)) * (1 - ind (49 ∣ m)) := by
    by_cases h4 : 4 ∣ m <;> by_cases h9 : 9 ∣ m <;>
      by_cases h25 : 25 ∣ m <;> by_cases h49 : 49 ∣ m <;>
      simp [isGood4, ind, h4, h9, h25, h49]
  have h36 : ind (4 ∣ m) * ind (9 ∣ m) = ind (36 ∣ m) := ind_mul_of_coprime coprime_4_9
  have h100 : ind (4 ∣ m) * ind (25 ∣ m) = ind (100 ∣ m) := ind_mul_of_coprime coprime_4_25
  have h196 : ind (4 ∣ m) * ind (49 ∣ m) = ind (196 ∣ m) := ind_mul_of_coprime coprime_4_49
  have h225 : ind (9 ∣ m) * ind (25 ∣ m) = ind (225 ∣ m) := ind_mul_of_coprime coprime_9_25
  have h441 : ind (9 ∣ m) * ind (49 ∣ m) = ind (441 ∣ m) := ind_mul_of_coprime coprime_9_49
  have h1225 : ind (25 ∣ m) * ind (49 ∣ m) = ind (1225 ∣ m) := ind_mul_of_coprime coprime_25_49
  have h900 : ind (36 ∣ m) * ind (25 ∣ m) = ind (900 ∣ m) := ind_mul_of_coprime coprime_36_25
  have h1764 : ind (36 ∣ m) * ind (49 ∣ m) = ind (1764 ∣ m) := ind_mul_of_coprime coprime_36_49
  have h4900 : ind (100 ∣ m) * ind (49 ∣ m) = ind (4900 ∣ m) := ind_mul_of_coprime coprime_100_49
  have h11025 : ind (225 ∣ m) * ind (49 ∣ m) = ind (11025 ∣ m) := ind_mul_of_coprime coprime_225_49
  have h44100 : ind (900 ∣ m) * ind (49 ∣ m) = ind (44100 ∣ m) := ind_mul_of_coprime coprime_900_49
  have hexp :
      (1 - ind (4 ∣ m)) * (1 - ind (9 ∣ m)) * (1 - ind (25 ∣ m)) * (1 - ind (49 ∣ m)) =
        1 - ind (4 ∣ m) - ind (9 ∣ m) - ind (25 ∣ m) - ind (49 ∣ m)
        + ind (4 ∣ m) * ind (9 ∣ m) + ind (4 ∣ m) * ind (25 ∣ m) + ind (4 ∣ m) * ind (49 ∣ m)
        + ind (9 ∣ m) * ind (25 ∣ m) + ind (9 ∣ m) * ind (49 ∣ m) + ind (25 ∣ m) * ind (49 ∣ m)
        - (ind (4 ∣ m) * ind (9 ∣ m)) * ind (25 ∣ m)
        - (ind (4 ∣ m) * ind (9 ∣ m)) * ind (49 ∣ m)
        - (ind (4 ∣ m) * ind (25 ∣ m)) * ind (49 ∣ m)
        - (ind (9 ∣ m) * ind (25 ∣ m)) * ind (49 ∣ m)
        + ((ind (4 ∣ m) * ind (9 ∣ m)) * ind (25 ∣ m)) * ind (49 ∣ m) := by ring
  rw [hprod, hexp, h36, h100, h196, h225, h441, h1225, h900, h1764, h4900, h11025, h44100]

private lemma nat_div_bounds_rat (x d : ℕ) (hd : 0 < d) :
    (x : ℚ) / (d : ℚ) - 1 ≤ ((x / d : ℕ) : ℚ) ∧ ((x / d : ℕ) : ℚ) ≤ (x : ℚ) / (d : ℚ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hle : x / d * d ≤ x := Nat.div_mul_le_self x d
  have hlt : x < (x / d + 1) * d := by
    have h1 := Nat.div_add_mod x d
    have h2 := Nat.mod_lt x hd
    nlinarith
  have hle_q : ((x / d : ℕ) : ℚ) * (d : ℚ) ≤ (x : ℚ) := by exact_mod_cast hle
  have hlt_q : (x : ℚ) < (((x / d : ℕ) : ℚ) + 1) * (d : ℚ) := by exact_mod_cast hlt
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hdq]
    linarith
  · rw [le_div_iff₀ hdq]
    exact hle_q

private lemma div_sub_bounds_rat {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) :
    ((b - a : ℕ) : ℚ) / (d : ℚ) - 1 ≤ ((b / d - a / d : ℕ) : ℚ) ∧
    ((b / d - a / d : ℕ) : ℚ) ≤ ((b - a : ℕ) : ℚ) / (d : ℚ) + 1 := by
  have hdiv_le : a / d ≤ b / d := Nat.div_le_div_right hab
  rw [Nat.cast_sub hdiv_le, Nat.cast_sub hab, sub_div]
  have ⟨ha1, ha2⟩ := nat_div_bounds_rat a d hd
  have ⟨hb1, hb2⟩ := nat_div_bounds_rat b d hd
  constructor <;> linarith

/-- Exact inclusion–exclusion bounds for `isGood4` on `Ioc a b`: density `768 / 1225 ± 15`. -/
lemma card_isGood4_Ioc_bounds {a b : ℕ} (hab : a ≤ b) :
    (768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) - 15 ≤ (((Finset.Ioc a b).filter isGood4).card : ℚ) ∧
    (((Finset.Ioc a b).filter isGood4).card : ℚ) ≤ (768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) + 15 := by
  have hsum_int :
      (((Finset.Ioc a b).filter isGood4).card : ℤ) =
        ((b - a : ℕ) : ℤ)
        - ((b / 4 - a / 4 : ℕ) : ℤ) - ((b / 9 - a / 9 : ℕ) : ℤ)
        - ((b / 25 - a / 25 : ℕ) : ℤ) - ((b / 49 - a / 49 : ℕ) : ℤ)
        + ((b / 36 - a / 36 : ℕ) : ℤ) + ((b / 100 - a / 100 : ℕ) : ℤ)
        + ((b / 196 - a / 196 : ℕ) : ℤ) + ((b / 225 - a / 225 : ℕ) : ℤ)
        + ((b / 441 - a / 441 : ℕ) : ℤ) + ((b / 1225 - a / 1225 : ℕ) : ℤ)
        - ((b / 900 - a / 900 : ℕ) : ℤ) - ((b / 1764 - a / 1764 : ℕ) : ℤ)
        - ((b / 4900 - a / 4900 : ℕ) : ℤ) - ((b / 11025 - a / 11025 : ℕ) : ℤ)
        + ((b / 44100 - a / 44100 : ℕ) : ℤ) := by
    rw [← sum_ind_eq_card]
    simp_rw [ind_isGood4_expand]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
               nsmul_eq_mul, mul_one, Nat.card_Ioc,
               sum_ind_dvd_Ioc a b 4 (by norm_num),
               sum_ind_dvd_Ioc a b 9 (by norm_num),
               sum_ind_dvd_Ioc a b 25 (by norm_num),
               sum_ind_dvd_Ioc a b 49 (by norm_num),
               sum_ind_dvd_Ioc a b 36 (by norm_num),
               sum_ind_dvd_Ioc a b 100 (by norm_num),
               sum_ind_dvd_Ioc a b 196 (by norm_num),
               sum_ind_dvd_Ioc a b 225 (by norm_num),
               sum_ind_dvd_Ioc a b 441 (by norm_num),
               sum_ind_dvd_Ioc a b 1225 (by norm_num),
               sum_ind_dvd_Ioc a b 900 (by norm_num),
               sum_ind_dvd_Ioc a b 1764 (by norm_num),
               sum_ind_dvd_Ioc a b 4900 (by norm_num),
               sum_ind_dvd_Ioc a b 11025 (by norm_num),
               sum_ind_dvd_Ioc a b 44100 (by norm_num)]
  have hsum_q :
      (((Finset.Ioc a b).filter isGood4).card : ℚ) =
        ((b - a : ℕ) : ℚ)
        - ((b / 4 - a / 4 : ℕ) : ℚ) - ((b / 9 - a / 9 : ℕ) : ℚ)
        - ((b / 25 - a / 25 : ℕ) : ℚ) - ((b / 49 - a / 49 : ℕ) : ℚ)
        + ((b / 36 - a / 36 : ℕ) : ℚ) + ((b / 100 - a / 100 : ℕ) : ℚ)
        + ((b / 196 - a / 196 : ℕ) : ℚ) + ((b / 225 - a / 225 : ℕ) : ℚ)
        + ((b / 441 - a / 441 : ℕ) : ℚ) + ((b / 1225 - a / 1225 : ℕ) : ℚ)
        - ((b / 900 - a / 900 : ℕ) : ℚ) - ((b / 1764 - a / 1764 : ℕ) : ℚ)
        - ((b / 4900 - a / 4900 : ℕ) : ℚ) - ((b / 11025 - a / 11025 : ℕ) : ℚ)
        + ((b / 44100 - a / 44100 : ℕ) : ℚ) := by
    exact_mod_cast hsum_int
  have ⟨h4l, h4u⟩ := div_sub_bounds_rat hab (d := 4) (by norm_num)
  have ⟨h9l, h9u⟩ := div_sub_bounds_rat hab (d := 9) (by norm_num)
  have ⟨h25l, h25u⟩ := div_sub_bounds_rat hab (d := 25) (by norm_num)
  have ⟨h49l, h49u⟩ := div_sub_bounds_rat hab (d := 49) (by norm_num)
  have ⟨h36l, h36u⟩ := div_sub_bounds_rat hab (d := 36) (by norm_num)
  have ⟨h100l, h100u⟩ := div_sub_bounds_rat hab (d := 100) (by norm_num)
  have ⟨h196l, h196u⟩ := div_sub_bounds_rat hab (d := 196) (by norm_num)
  have ⟨h225l, h225u⟩ := div_sub_bounds_rat hab (d := 225) (by norm_num)
  have ⟨h441l, h441u⟩ := div_sub_bounds_rat hab (d := 441) (by norm_num)
  have ⟨h1225l, h1225u⟩ := div_sub_bounds_rat hab (d := 1225) (by norm_num)
  have ⟨h900l, h900u⟩ := div_sub_bounds_rat hab (d := 900) (by norm_num)
  have ⟨h1764l, h1764u⟩ := div_sub_bounds_rat hab (d := 1764) (by norm_num)
  have ⟨h4900l, h4900u⟩ := div_sub_bounds_rat hab (d := 4900) (by norm_num)
  have ⟨h11025l, h11025u⟩ := div_sub_bounds_rat hab (d := 11025) (by norm_num)
  have ⟨h44100l, h44100u⟩ := div_sub_bounds_rat hab (d := 44100) (by norm_num)
  rw [hsum_q]
  simp only [Nat.cast_ofNat] at *
  constructor <;> linarith

/-! ## Section 5: Elementary Squarefree Lower Bound (Zero Analytic Number Theory) -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℚ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
    have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg (fun x _ => hg x)
    linarith

private lemma sum_inv_sq_le (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℚ) / (q : ℚ) ^ 2 ≤
      2 - (if Q = 0 then (2 : ℚ) else 1 / (Q : ℚ)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hIcc : Finset.Icc 1 (Q + 1) = insert (Q + 1) (Finset.Icc 1 Q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : Q + 1 ∉ Finset.Icc 1 Q := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    by_cases hQ : Q = 0
    · subst hQ; norm_num
    · simp only [hQ, Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
      have hQpos : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)
      have hstep : (1 : ℚ) / ((Q + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / (Q : ℚ) - 1 / ((Q + 1 : ℕ) : ℚ) := by
        push_cast
        have h1 : (0 : ℚ) < (Q : ℚ) + 1 := by linarith
        field_simp
        nlinarith
      linarith

/-- Candidate prime-square divisors `k ∈ [11, √b]` coprime to `30`. -/
def candK (b : ℕ) : Finset ℕ :=
  (Finset.Icc 11 (Nat.sqrt b)).filter isCoprime30

private lemma sum_candK_inv_sq_le (b : ℕ) :
    ∑ k ∈ candK b, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 743 / 18000 := by
  let S_small := (candK b).filter (· < 30)
  let S_large := (candK b).filter (30 ≤ ·)
  have hsplit : candK b = S_small ∪ S_large := by
    ext k
    simp only [S_small, S_large, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      by_cases h : k < 30
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr ⟨hk, by omega⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint S_small S_large := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S_small, S_large, Finset.mem_filter] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Bound the small part k < 30
  have hsmall_sub : S_small ⊆ ({11, 13, 17, 19, 23, 29} : Finset ℕ) := by
    intro k hk
    simp only [S_small, candK, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨⟨hk11, _⟩, hcop⟩, hk30⟩
    have hmem : k % 30 ∈ res30 := mod30_mem_res30 hcop
    rw [Nat.mod_eq_of_lt hk30] at hmem
    simp only [res30, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    omega
  have hsmall : ∑ k ∈ S_small, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 47 / 2000 := by
    calc ∑ k ∈ S_small, (1 : ℚ) / (k : ℚ) ^ 2
        ≤ ∑ k ∈ ({11, 13, 17, 19, 23, 29} : Finset ℕ), (1 : ℚ) / (k : ℚ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsmall_sub (fun _ _ _ => by positivity)
      _ ≤ 47 / 2000 := by simp; norm_num
  -- Bound the large part k ≥ 30
  let Q := Nat.sqrt b / 30
  let block : ℕ → Finset ℕ := fun q => res30.image (fun r => 30 * q + r)
  have hlarge_sub : S_large ⊆ (Finset.Icc 1 Q).biUnion block := by
    intro k hk
    simp only [S_large, candK, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨⟨_, hksqrt⟩, hcop⟩, hk30⟩
    have hmem : k % 30 ∈ res30 := mod30_mem_res30 hcop
    simp only [Finset.mem_biUnion, Finset.mem_Icc, block, Finset.mem_image]
    refine ⟨k / 30, ⟨by omega, Nat.div_le_div_right hksqrt⟩, k % 30, hmem, by omega⟩
  have hblock_le : ∀ q ∈ Finset.Icc 1 Q,
      ∑ k ∈ block q, (1 : ℚ) / (k : ℚ) ^ 2 ≤ (2 : ℚ) / 225 * (1 / (q : ℚ) ^ 2) := by
    intro q hq
    simp only [Finset.mem_Icc] at hq
    have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ k ∈ block q, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / (900 * (q : ℚ) ^ 2) := by
      intro k hk
      simp only [block, Finset.mem_image] at hk
      rcases hk with ⟨r, _, rfl⟩
      have h30q : (30 * (q : ℚ)) ≤ ((30 * q + r : ℕ) : ℚ) := by push_cast; linarith
      have hpos : (0 : ℚ) < ((30 * q + r : ℕ) : ℚ) := by linarith
      have hsq : 900 * (q : ℚ) ^ 2 ≤ ((30 * q + r : ℕ) : ℚ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc ∑ k ∈ block q, (1 : ℚ) / (k : ℚ) ^ 2
        ≤ ∑ _k ∈ block q, (1 : ℚ) / (900 * (q : ℚ) ^ 2) := Finset.sum_le_sum hterm
      _ = (block q).card * ((1 : ℚ) / (900 * (q : ℚ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 8 * ((1 : ℚ) / (900 * (q : ℚ) ^ 2)) := by
          have hcard : (block q).card ≤ 8 :=
            le_trans Finset.card_image_le (by rw [card_res30])
          have hcard_q : ((block q).card : ℚ) ≤ 8 := by exact_mod_cast hcard
          have hnn : (0 : ℚ) ≤ 1 / (900 * (q : ℚ) ^ 2) := by positivity
          exact mul_le_mul_of_nonneg_right hcard_q hnn
      _ = (2 : ℚ) / 225 * (1 / (q : ℚ) ^ 2) := by ring
  have hlarge : ∑ k ∈ S_large, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 4 / 225 := by
    calc ∑ k ∈ S_large, (1 : ℚ) / (k : ℚ) ^ 2
        ≤ ∑ k ∈ (Finset.Icc 1 Q).biUnion block, (1 : ℚ) / (k : ℚ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hlarge_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ block q, (1 : ℚ) / (k : ℚ) ^ 2 :=
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, (2 : ℚ) / 225 * (1 / (q : ℚ) ^ 2) :=
          Finset.sum_le_sum hblock_le
      _ = (2 : ℚ) / 225 * ∑ q ∈ Finset.Icc 1 Q, (1 : ℚ) / (q : ℚ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℚ) / 225 * 2 := by
          have hQ := sum_inv_sq_le Q
          have hle2 : ∑ q ∈ Finset.Icc 1 Q, (1 : ℚ) / (q : ℚ) ^ 2 ≤ 2 := by
            split_ifs at hQ with h0
            · linarith
            · have : (0 : ℚ) ≤ 1 / (Q : ℚ) := by positivity
              linarith
          linarith
      _ = 4 / 225 := by norm_num
  linarith

private lemma exists_prime_sq_dvd_of_not_sqfree {m : ℕ} (hns : ¬Squarefree m) :
    ∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ∣ m := by
  unfold Squarefree at hns
  push Not at hns
  rcases hns with ⟨x, hxx, hnu⟩
  have hx1 : x ≠ 1 := fun h => hnu (h ▸ isUnit_one)
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
  refine ⟨p, hp, ?_⟩
  rw [sq]
  exact dvd_trans (mul_dvd_mul hpx hpx) hxx

/-- Elementary finite lower bound on squarefree numbers in `Ioc a b`:
    `#{(a, b] ∩ Squarefree} ≥ (276112 / 459375) * (b - a) - 16 * √b - 15`. -/
lemma card_squarefree_Ioc_ge {a b : ℕ} (hab : a ≤ b) :
    (276112 : ℚ) / 459375 * ((b - a : ℕ) : ℚ) - 16 * (Nat.sqrt b : ℚ) - 15 ≤
      (((Finset.Ioc a b).filter Squarefree).card : ℚ) := by
  let G := (Finset.Ioc a b).filter isGood4
  let G_bad := G.filter (fun m => ¬Squarefree m)
  let G_good := G.filter Squarefree
  have hpart : G.card = G_good.card + G_bad.card := by
    simpa [G_good, G_bad] using (card_filter_add_card_filter_not G Squarefree).symm
  have hgood_sub : G_good ⊆ (Finset.Ioc a b).filter Squarefree := by
    intro m hm
    simp only [G_good, G, Finset.mem_filter] at hm ⊢
    exact ⟨hm.1.1, hm.2⟩
  have hgood_le : G_good.card ≤ ((Finset.Ioc a b).filter Squarefree).card :=
    Finset.card_le_card hgood_sub
  -- Cover G_bad by multiples of k^2 for k ∈ candK b
  let cover : ℕ → Finset ℕ := fun k =>
    ((Finset.Ioc (a / k ^ 2) (b / k ^ 2)).filter isGood4).image (fun t => t * k ^ 2)
  have hbad_sub : G_bad ⊆ (candK b).biUnion cover := by
    intro m hm
    simp only [G_bad, G, Finset.mem_filter, Finset.mem_Ioc] at hm
    rcases hm with ⟨⟨⟨ham, hmb⟩, hgood⟩, hns⟩
    obtain ⟨p, hp, hp2m⟩ := exists_prime_sq_dvd_of_not_sqfree hns
    have hp_not2 : p ≠ 2 := fun h => hgood.1 (by simpa [h] using hp2m)
    have hp_not3 : p ≠ 3 := fun h => hgood.2.1 (by simpa [h] using hp2m)
    have hp_not5 : p ≠ 5 := fun h => hgood.2.2.1 (by simpa [h] using hp2m)
    have hp_not7 : p ≠ 7 := fun h => hgood.2.2.2 (by simpa [h] using hp2m)
    have hp_ge11 : 11 ≤ p := by
      by_contra hlt
      push Not at hlt
      interval_cases p <;> contradiction
    have hp_cop30 : isCoprime30 p := by
      refine ⟨?_, ?_, ?_⟩
      · intro h2; exact hp_not2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
      · intro h3; exact hp_not3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
      · intro h5; exact hp_not5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5).symm
    have hp_le_sqrt : p ≤ Nat.sqrt b := by
      rw [Nat.le_sqrt, ← sq]
      exact le_trans (Nat.le_of_dvd (by omega) hp2m) hmb
    obtain ⟨t, ht⟩ := hp2m
    have hp2_pos : 0 < p ^ 2 := by have := hp.pos; positivity
    simp only [Finset.mem_biUnion, candK, Finset.mem_filter, Finset.mem_Icc,
               cover, Finset.mem_image, Finset.mem_Ioc]
    refine ⟨p, ⟨⟨hp_ge11, hp_le_sqrt⟩, hp_cop30⟩, t, ⟨⟨?_, ?_⟩, ?_⟩, by linarith⟩
    · rw [div_lt_iff_lt_mul' hp2_pos]; linarith
    · rw [Nat.le_div_iff_mul_le hp2_pos]; linarith
    · have ht_dvd : t ∣ m := ⟨p ^ 2, by linarith⟩
      exact ⟨fun h => hgood.1 (dvd_trans h ht_dvd),
             fun h => hgood.2.1 (dvd_trans h ht_dvd),
             fun h => hgood.2.2.1 (dvd_trans h ht_dvd),
             fun h => hgood.2.2.2 (dvd_trans h ht_dvd)⟩
  -- Bound |G_bad|
  have hbad_card : (G_bad.card : ℚ) ≤
      (768 : ℚ) / 1225 * (743 / 18000) * ((b - a : ℕ) : ℚ) + 16 * (Nat.sqrt b : ℚ) := by
    have h1 : G_bad.card ≤ ∑ k ∈ candK b, (cover k).card :=
      le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
    have h1q : (G_bad.card : ℚ) ≤ ∑ k ∈ candK b, ((cover k).card : ℚ) := by exact_mod_cast h1
    have hterm : ∀ k ∈ candK b,
        ((cover k).card : ℚ) ≤
          (768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 2) + 16 := by
      intro k hk
      simp only [candK, Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : 0 < k := by omega
      have hk2 : 0 < k ^ 2 := by positivity
      have himg : ((cover k).card : ℚ) ≤
          (((Finset.Ioc (a / k ^ 2) (b / k ^ 2)).filter isGood4).card : ℚ) := by
        exact_mod_cast Finset.card_image_le
      have hdiv_le : a / k ^ 2 ≤ b / k ^ 2 := Nat.div_le_div_right hab
      have hgood_u := (card_isGood4_Ioc_bounds hdiv_le).2
      have hds_u := (div_sub_bounds_rat hab hk2).2
      have hcast : ((k ^ 2 : ℕ) : ℚ) = (k : ℚ) ^ 2 := by push_cast; rfl
      rw [hcast] at hds_u
      calc ((cover k).card : ℚ)
          ≤ (768 : ℚ) / 1225 * ((b / k ^ 2 - a / k ^ 2 : ℕ) : ℚ) + 15 := le_trans himg hgood_u
        _ ≤ (768 : ℚ) / 1225 * (((b - a : ℕ) : ℚ) / (k : ℚ) ^ 2 + 1) + 15 := by linarith
        _ ≤ (768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 2) + 16 := by
            ring_nf; linarith
    have hcand_card : ((candK b).card : ℚ) ≤ (Nat.sqrt b : ℚ) := by
      have hsub : candK b ⊆ Finset.Icc 1 (Nat.sqrt b) := by
        intro k hk
        simp only [candK, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        omega
      have hc : (candK b).card ≤ Nat.sqrt b := by
        calc (candK b).card ≤ (Finset.Icc 1 (Nat.sqrt b)).card := Finset.card_le_card hsub
          _ = Nat.sqrt b := by simp
      exact_mod_cast hc
    have hsum_k := sum_candK_inv_sq_le b
    calc (G_bad.card : ℚ)
        ≤ ∑ k ∈ candK b, ((768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 2) + 16) :=
          le_trans h1q (Finset.sum_le_sum hterm)
      _ = (768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) * (∑ k ∈ candK b, (1 : ℚ) / (k : ℚ) ^ 2)
            + 16 * ((candK b).card : ℚ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) * (743 / 18000) + 16 * (Nat.sqrt b : ℚ) := by
          have hmul1 : (768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) * (∑ k ∈ candK b, (1 : ℚ) / (k : ℚ) ^ 2)
              ≤ (768 : ℚ) / 1225 * ((b - a : ℕ) : ℚ) * (743 / 18000) :=
            mul_le_mul_of_nonneg_left hsum_k (by positivity)
          linarith
      _ = (768 : ℚ) / 1225 * (743 / 18000) * ((b - a : ℕ) : ℚ) + 16 * (Nat.sqrt b : ℚ) := by ring
  -- Combine |G| ≥ (768/1225)(b - a) - 15 with |G_bad|
  have hG_low := (card_isGood4_Ioc_bounds hab).1
  have hpart_q : (G.card : ℚ) = (G_good.card : ℚ) + (G_bad.card : ℚ) := by exact_mod_cast hpart
  have hgood_q : (G_good.card : ℚ) ≤ (((Finset.Ioc a b).filter Squarefree).card : ℚ) := by
    exact_mod_cast hgood_le
  linarith

/-! ## Section 6: Lower Bound `f n / n ≥ 429 / 1000` for `n ≥ 10 ^ 12` -/

private lemma card_fiber_ge {n d : ℕ} (hd : 0 < d) :
    (138056 : ℚ) / 459375 * ((1 : ℚ) / (d : ℚ) ^ 2) * (n : ℚ) - 16 * (Nat.sqrt n : ℚ) - 16 ≤
      (((Finset.Ioc ((n / 2) / d ^ 2) (n / d ^ 2)).filter Squarefree).card : ℚ) := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hab : (n / 2) / d ^ 2 ≤ n / d ^ 2 := Nat.div_le_div_right (Nat.div_le_self n 2)
  have hsq := card_squarefree_Ioc_ge hab
  have hsqrt : (Nat.sqrt (n / d ^ 2) : ℚ) ≤ (Nat.sqrt n : ℚ) := by
    exact_mod_cast Nat.sqrt_le_sqrt (Nat.div_le_self n (d ^ 2))
  have hb_low := (nat_div_bounds_rat n (d ^ 2) hd2).1
  have ha_high : (((n / 2) / d ^ 2 : ℕ) : ℚ) ≤ (n : ℚ) / (2 * (d : ℚ) ^ 2) := by
    have h1 := (nat_div_bounds_rat (n / 2) (d ^ 2) hd2).2
    have h2 := (nat_div_bounds_rat n 2 (by norm_num)).2
    have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
    have hcast : ((d ^ 2 : ℕ) : ℚ) = (d : ℚ) ^ 2 := by push_cast; rfl
    rw [hcast] at h1
    have hdiv : ((n / 2 : ℕ) : ℚ) / (d : ℚ) ^ 2 ≤ (n : ℚ) / (2 * (d : ℚ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hdiff :
      (n : ℚ) / (2 * (d : ℚ) ^ 2) - 1 ≤ ((n / d ^ 2 - (n / 2) / d ^ 2 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hab]
    have hcast : ((d ^ 2 : ℕ) : ℚ) = (d : ℚ) ^ 2 := by push_cast; rfl
    rw [hcast] at hb_low
    have : (n : ℚ) / (d : ℚ) ^ 2 - (n : ℚ) / (2 * (d : ℚ) ^ 2) = (n : ℚ) / (2 * (d : ℚ) ^ 2) := by
      ring
    linarith
  have hcoeff :
      (138056 : ℚ) / 459375 * ((1 : ℚ) / (d : ℚ) ^ 2) * (n : ℚ) - 1 ≤
        (276112 : ℚ) / 459375 * ((n / d ^ 2 - (n / 2) / d ^ 2 : ℕ) : ℚ) := by
    have hmul : (276112 : ℚ) / 459375 * ((n : ℚ) / (2 * (d : ℚ) ^ 2) - 1) ≤
        (276112 : ℚ) / 459375 * ((n / d ^ 2 - (n / 2) / d ^ 2 : ℕ) : ℚ) := by linarith
    have halg : (276112 : ℚ) / 459375 * ((n : ℚ) / (2 * (d : ℚ) ^ 2) - 1) =
        (138056 : ℚ) / 459375 * ((1 : ℚ) / (d : ℚ) ^ 2) * (n : ℚ) - 276112 / 459375 := by ring
    linarith
  linarith

/-- Explicit lower bound for all `n ≥ 10 ^ 12`: `f n / n ≥ 429 / 1000`. -/
theorem f_div_ge_429_1000 {n : ℕ} (hn : 10 ^ 12 ≤ n) :
    (429 : ℚ) / 1000 ≤ (f n : ℚ) / (n : ℚ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hle_f : ((A_set D8 n).card : ℚ) ≤ (f n : ℚ) := by
    exact_mod_cast card_le_f (A_set_admissible isLacunary_D8 n)
  have hcard_eq : ((A_set D8 n).card : ℚ) =
      ∑ d ∈ D8, (((Finset.Ioc ((n / 2) / d ^ 2) (n / d ^ 2)).filter Squarefree).card : ℚ) := by
    exact_mod_cast card_A_set_eq_sum isLacunary_D8 n
  have hsum_low :
      (138056 : ℚ) / 459375 * (∑ d ∈ D8, (1 : ℚ) / (d : ℚ) ^ 2) * (n : ℚ)
        - 128 * (Nat.sqrt n : ℚ) - 128 ≤ ((A_set D8 n).card : ℚ) := by
    rw [hcard_eq]
    have hpt : ∀ d ∈ D8,
        (138056 : ℚ) / 459375 * ((1 : ℚ) / (d : ℚ) ^ 2) * (n : ℚ) - 16 * (Nat.sqrt n : ℚ) - 16 ≤
          (((Finset.Ioc ((n / 2) / d ^ 2) (n / d ^ 2)).filter Squarefree).card : ℚ) :=
      fun d hd => card_fiber_ge (isLacunary_D8.1 d hd)
    have hD8_card : (D8.card : ℚ) = 8 := by exact_mod_cast card_D8
    calc (138056 : ℚ) / 459375 * (∑ d ∈ D8, (1 : ℚ) / (d : ℚ) ^ 2) * (n : ℚ)
            - 128 * (Nat.sqrt n : ℚ) - 128
        = ∑ d ∈ D8, ((138056 : ℚ) / 459375 * ((1 : ℚ) / (d : ℚ) ^ 2) * (n : ℚ)
            - 16 * (Nat.sqrt n : ℚ) - 16) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                     ← Finset.mul_sum, ← Finset.sum_mul, hD8_card]
          ring
      _ ≤ ∑ d ∈ D8, (((Finset.Ioc ((n / 2) / d ^ 2) (n / d ^ 2)).filter Squarefree).card : ℚ) :=
          Finset.sum_le_sum hpt
  have hconst : (4293 : ℚ) / 10000 ≤
      (138056 : ℚ) / 459375 * (∑ d ∈ D8, (1 : ℚ) / (d : ℚ) ^ 2) := by
    simp [D8]; norm_num
  have hsqrt_le : (Nat.sqrt n : ℚ) ≤ (n : ℚ) / 10 ^ 6 := by
    have hnat : 10 ^ 6 * Nat.sqrt n ≤ n := by
      have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      nlinarith
    have hq : (10 ^ 6 : ℚ) * (Nat.sqrt n : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnat
    linarith
  have hn_q : (10 ^ 12 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnum : (429 : ℚ) / 1000 * (n : ℚ) ≤ (f n : ℚ) := by
    have hmul : (4293 : ℚ) / 10000 * (n : ℚ) ≤
        (138056 : ℚ) / 459375 * (∑ d ∈ D8, (1 : ℚ) / (d : ℚ) ^ 2) * (n : ℚ) :=
      mul_le_mul_of_nonneg_right hconst (le_of_lt hn_pos)
    linarith
  rw [le_div_iff₀ hn_pos]
  exact hnum

/-! ## Section 7: Universal Upper Bound `(1 / 2) * c_GP ≤ 3 / 7` -/

/-- `AvoidsRatio2GP B` means `B` contains no 3-term GP of the form `(m, 2m, 4m)` with `m > 0`.
    Every 3-GP-free set (rational ratio, integer ratio, or Rankin greedy) satisfies this. -/
def AvoidsRatio2GP (B : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ¬(m ∈ B ∧ 2 * m ∈ B ∧ 4 * m ∈ B)

private lemma pow_two_mul_odd_inj {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : 2 ^ a * u = 2 ^ a * (2 ^ (b - a) * v) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact h
      have hu_eq : u = 2 ^ (b - a) * v := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
      have h2_dvd : 2 ∣ u := by
        rw [hu_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) v
      rcases hu with ⟨k, hk⟩
      rcases h2_dvd with ⟨t, ht⟩
      omega
    · have hmul : 2 ^ b * (2 ^ (a - b) * u) = 2 ^ b * v := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        exact h
      have hv_eq : v = 2 ^ (a - b) * u := (Nat.eq_of_mul_eq_mul_left (by positivity) hmul).symm
      have h2_dvd : 2 ∣ v := by
        rw [hv_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u
      rcases hv with ⟨k, hk⟩
      rcases h2_dvd with ⟨t, ht⟩
      omega
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

private lemma geom_sum_eight (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (1 : ℚ) / (8 * (8 : ℚ) ^ j) =
      (1 - (1 : ℚ) / (8 : ℚ) ^ (J + 1)) / 7 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma le_eight_pow_succ (J : ℕ) : J ≤ 8 ^ (J + 1) := by
  induction J with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 ≤ 8 ^ (k + 1) + 1 := Nat.add_le_add_right ih 1
      _ ≤ 8 ^ (k + 1) * 8 := by
          have : 1 ≤ 8 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          omega
      _ = 8 ^ (k + 2) := (pow_succ 8 (k + 1)).symm

/-- Finite-depth disjoint-triple upper bound for any set avoiding `(m, 2m, 4m)`. -/
lemma card_avoidsRatio2GP_le (B : Set ℕ) (hB : AvoidsRatio2GP B) (n J : ℕ) :
    (((Finset.Icc 1 n).filter (· ∈ B)).card : ℚ) ≤
      (1 - (1 - (1 : ℚ) / (8 : ℚ) ^ (J + 1)) / 7) * (n : ℚ) + ((J + 1 : ℕ) : ℚ) / 2 := by
  let layer : ℕ → Finset ℕ := fun j =>
    ((Finset.Icc 1 ((n / 4) / 8 ^ j)).filter Odd).image (fun u => 8 ^ j * u)
  let M : Finset ℕ := (Finset.range (J + 1)).biUnion layer
  let triple : ℕ → Finset ℕ := fun m => {m, 2 * m, 4 * m}
  -- Layers are pairwise disjoint
  have hlayer_disj : (Finset.range (J + 1) : Set ℕ).PairwiseDisjoint layer := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [layer, Finset.mem_image, Finset.mem_filter] at hm₁ hm₂
    rcases hm₁ with ⟨u₁, ⟨_, hu₁⟩, rfl⟩
    rcases hm₂ with ⟨u₂, ⟨_, hu₂⟩, heq⟩
    have hpow : 2 ^ (3 * j₂) * u₂ = 2 ^ (3 * j₁) * u₁ := by
      have h8 : ∀ k : ℕ, 8 ^ k = 2 ^ (3 * k) := fun k => by rw [pow_mul]; norm_num
      simpa [h8] using heq
    have ⟨hj, _⟩ := pow_two_mul_odd_inj hu₂ hu₁ hpow
    exact hne (by omega)
  -- Every m ∈ M has representation 8^j * u with u odd and 4 * m ≤ n
  have hM_mem : ∀ m ∈ M, ∃ j u, Odd u ∧ 1 ≤ u ∧ m = 8 ^ j * u ∧ 4 * m ≤ n := by
    intro m hm
    simp only [M, layer, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
               Finset.mem_Icc] at hm
    rcases hm with ⟨j, _, u, ⟨⟨hu1, hule⟩, hu_odd⟩, rfl⟩
    refine ⟨j, u, hu_odd, hu1, rfl, ?_⟩
    have h1 : u * 8 ^ j ≤ n / 4 := (Nat.le_div_iff_mul_le (by positivity)).mp hule
    have h2 : (n / 4) * 4 ≤ n := Nat.div_mul_le_self n 4
    nlinarith
  -- Triples {m, 2m, 4m} over m ∈ M are pairwise disjoint
  have htriple_disj : (M : Set ℕ).PairwiseDisjoint triple := by
    intro m₁ hm₁ m₂ hm₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j₁, u₁, hu₁, _, rfl, _⟩ := hM_mem m₁ hm₁
    obtain ⟨j₂, u₂, hu₂, _, rfl, _⟩ := hM_mem m₂ hm₂
    have h8 : ∀ k : ℕ, 8 ^ k = 2 ^ (3 * k) := fun k => by rw [pow_mul]; norm_num
    have hform : ∀ (j u : ℕ), x ∈ triple (8 ^ j * u) →
        ∃ r < 3, x = 2 ^ (3 * j + r) * u := by
      intro j u hx
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by omega, by rw [add_zero, ← h8]⟩
      · exact ⟨1, by omega, by rw [pow_add, pow_one, ← h8]; ring⟩
      · exact ⟨2, by omega, by rw [pow_add, ← h8]; norm_num; ring⟩
    obtain ⟨r₁, hr₁, hx_eq₁⟩ := hform j₁ u₁ hx₁
    obtain ⟨r₂, hr₂, hx_eq₂⟩ := hform j₂ u₂ hx₂
    have ⟨hpow, hu⟩ := pow_two_mul_odd_inj hu₁ hu₂ (hx_eq₁.symm.trans hx_eq₂)
    have hj : j₁ = j₂ := by omega
    subst hj; subst hu
    exact hne rfl
  -- Each triple T_m omits at least one element from B inside Icc 1 n
  have homit : ∀ m ∈ M, ∃ x ∈ triple m, x ∈ (Finset.Icc 1 n).filter (· ∉ B) := by
    intro m hm
    obtain ⟨j, u, _, hu1, rfl, h4m⟩ := hM_mem m hm
    have hm_pos : 0 < 8 ^ j * u := Nat.mul_pos (by positivity) (by omega)
    have hnotall := hB (8 ^ j * u) hm_pos
    by_cases h1 : 8 ^ j * u ∈ B
    · by_cases h2 : 2 * (8 ^ j * u) ∈ B
      · have h4 : 4 * (8 ^ j * u) ∉ B := fun h4 => hnotall ⟨h1, h2, h4⟩
        refine ⟨4 * (8 ^ j * u), by simp [triple], ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, h4m⟩, h4⟩
      · refine ⟨2 * (8 ^ j * u), by simp [triple], ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, h2⟩
    · refine ⟨8 ^ j * u, by simp [triple], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, h1⟩
  -- Therefore |{1..n} \ B| ≥ |M|
  have hM_le_omit : M.card ≤ ((Finset.Icc 1 n).filter (· ∉ B)).card := by
    let pick : ℕ → ℕ := fun m =>
      if h : m ∈ M then Classical.choose (homit m h) else 0
    have hpick_sub : M.image pick ⊆ (Finset.Icc 1 n).filter (· ∉ B) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      rcases hx with ⟨m, hm, rfl⟩
      simp only [pick, hm, ↓reduceDIte]
      exact (Classical.choose_spec (homit m hm)).2
    have hpick_inj : Set.InjOn pick (M : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      by_contra hne
      have hm₁' : m₁ ∈ M := hm₁
      have hm₂' : m₂ ∈ M := hm₂
      have hx₁ : pick m₁ ∈ triple m₁ := by
        simp only [pick, hm₁', ↓reduceDIte]
        exact (Classical.choose_spec (homit m₁ hm₁')).1
      have hx₂ : pick m₂ ∈ triple m₂ := by
        simp only [pick, hm₂', ↓reduceDIte]
        exact (Classical.choose_spec (homit m₂ hm₂')).1
      rw [heq] at hx₁
      exact Finset.disjoint_left.mp (htriple_disj hm₁ hm₂ hne) hx₁ hx₂
    calc M.card = (M.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
      _ ≤ ((Finset.Icc 1 n).filter (· ∉ B)).card := Finset.card_le_card hpick_sub
  -- Lower bound |M|
  have hM_low :
      (1 - (1 : ℚ) / (8 : ℚ) ^ (J + 1)) / 7 * (n : ℚ) - ((J + 1 : ℕ) : ℚ) / 2 ≤ (M.card : ℚ) := by
    have hM_eq : M.card = ∑ j ∈ Finset.range (J + 1), (layer j).card :=
      Finset.card_biUnion hlayer_disj
    have hlayer_low : ∀ j ∈ Finset.range (J + 1),
        (n : ℚ) / (8 * (8 : ℚ) ^ j) - 1 / 2 ≤ ((layer j).card : ℚ) := by
      intro j _
      have hinj : Function.Injective (fun u => 8 ^ j * u) :=
        fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h
      have hcard_eq : (layer j).card = ((Finset.Icc 1 ((n / 4) / 8 ^ j)).filter Odd).card :=
        Finset.card_image_of_injective _ hinj
      let X := (n / 4) / 8 ^ j
      have hodd_ge : (X + 1) / 2 ≤ ((Finset.Icc 1 X).filter Odd).card := by
        let fodd : ℕ → ℕ := fun k => 2 * k + 1
        have hsub : (Finset.range ((X + 1) / 2)).image fodd ⊆ (Finset.Icc 1 X).filter Odd := by
          intro y hy
          simp only [Finset.mem_image, Finset.mem_range, fodd] at hy
          rcases hy with ⟨k, hk, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
        calc (X + 1) / 2 = (Finset.range ((X + 1) / 2)).card := (Finset.card_range _).symm
          _ = ((Finset.range ((X + 1) / 2)).image fodd).card :=
              (Finset.card_image_of_injective _ (fun _ _ h => by dsimp [fodd] at h; omega)).symm
          _ ≤ ((Finset.Icc 1 X).filter Odd).card := Finset.card_le_card hsub
      have h2X : (X : ℚ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℚ) := by
        have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
        have hq : (X : ℚ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hnat
        linarith
      have hX_low : (n : ℚ) / (4 * (8 : ℚ) ^ j) - 1 ≤ (X : ℚ) := by
        have hXeq : X = n / (4 * 8 ^ j) := Nat.div_div_eq_div_mul n 4 (8 ^ j)
        rw [hXeq]
        have hb := (nat_div_bounds_rat n (4 * 8 ^ j) (by positivity)).1
        have hcast : ((4 * 8 ^ j : ℕ) : ℚ) = 4 * (8 : ℚ) ^ j := by push_cast; rfl
        rwa [hcast] at hb
      have hcard_q : (((X + 1) / 2 : ℕ) : ℚ) ≤ ((layer j).card : ℚ) := by
        rw [hcard_eq]; exact_mod_cast hodd_ge
      have hdiv2 : ((n : ℚ) / (4 * (8 : ℚ) ^ j) - 1) / 2 = (n : ℚ) / (8 * (8 : ℚ) ^ j) - 1 / 2 := by
        ring
      linarith
    have hMq : (M.card : ℚ) = ∑ j ∈ Finset.range (J + 1), ((layer j).card : ℚ) := by
      exact_mod_cast hM_eq
    rw [hMq]
    calc (1 - (1 : ℚ) / (8 : ℚ) ^ (J + 1)) / 7 * (n : ℚ) - ((J + 1 : ℕ) : ℚ) / 2
        = (∑ j ∈ Finset.range (J + 1), (1 : ℚ) / (8 * (8 : ℚ) ^ j)) * (n : ℚ)
            - ∑ _j ∈ Finset.range (J + 1), ((1 : ℚ) / 2) := by
          rw [geom_sum_eight J, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ = ∑ j ∈ Finset.range (J + 1), ((n : ℚ) / (8 * (8 : ℚ) ^ j) - 1 / 2) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
      _ ≤ ∑ j ∈ Finset.range (J + 1), ((layer j).card : ℚ) := Finset.sum_le_sum hlayer_low
  -- Finish: |B ∩ [1, n]| + |[1, n] \ B| = n
  have hpart :
      ((Finset.Icc 1 n).filter (· ∈ B)).card + ((Finset.Icc 1 n).filter (· ∉ B)).card = n := by
    simpa using card_filter_add_card_filter_not (Finset.Icc 1 n) (· ∈ B)
  have hpart_q :
      (((Finset.Icc 1 n).filter (· ∈ B)).card : ℚ) +
        (((Finset.Icc 1 n).filter (· ∉ B)).card : ℚ) = (n : ℚ) := by exact_mod_cast hpart
  have hM_le_q : (M.card : ℚ) ≤ (((Finset.Icc 1 n).filter (· ∉ B)).card : ℚ) := by
    exact_mod_cast hM_le_omit
  linarith

/-! ## Section 8: Main Refutation Theorems for YTA-0005 -/

/-- **Main Theorem 1 (Uniform Quantitative Refutation):**
    For every set `B ⊆ ℕ` avoiding `(m, 2m, 4m)` and every `n ≥ 10 ^ 12`,
    `(f n) / n` strictly exceeds `|B ∩ {1, ..., n}| / (2 * n)` by more than `1 / 2500`. -/
theorem yta0005_refutation_uniform (B : Set ℕ) (hB : AvoidsRatio2GP B) :
    ∀ n ≥ 10 ^ 12,
      (((Finset.Icc 1 n).filter (· ∈ B)).card : ℚ) / (2 * (n : ℚ)) + 1 / 2500 <
        (f n : ℚ) / (n : ℚ) := by
  intro n hn
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hn_q : (10 ^ 12 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hf := f_div_ge_429_1000 hn
  have hB_le := card_avoidsRatio2GP_le B hB n 4
  have hB_div :
      (((Finset.Icc 1 n).filter (· ∈ B)).card : ℚ) / (2 * (n : ℚ)) ≤
        196609 / 458752 + 5 / (4 * (n : ℚ)) := by
    rw [div_le_iff₀ (by positivity)]
    have hnum : (1 - (1 - (1 : ℚ) / (8 : ℚ) ^ (4 + 1)) / 7) = 196609 / 229376 := by norm_num
    have h5 : (((4 + 1 : ℕ) : ℚ) / 2) = 5 / 2 := by norm_num
    rw [hnum, h5] at hB_le
    have halg : (196609 / 458752 + 5 / (4 * (n : ℚ))) * (2 * (n : ℚ)) =
        196609 / 229376 * (n : ℚ) + 5 / 2 := by field_simp; ring
    linarith
  have htail : 5 / (4 * (n : ℚ)) ≤ 5 / (4 * (10 ^ 12 : ℚ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- **Main Theorem 2 (Asymptotic Refutation of YTA-0005):**
    There exist explicit rational constants `c_high = 3 / 7 < 429 / 1000 = c_low` such that:
    - eventually `f n / n ≥ c_low`, while
    - for every 3-GP-free set `B`, `(1 / 2) * upper_density(B) ≤ c_high`.

    Hence `lim_{n → ∞} f n / n` cannot equal `(1 / 2) * c_GP`. -/
theorem yta0005_false :
    ∃ c_low c_high : ℚ, c_high < c_low ∧
      (∃ N : ℕ, ∀ n ≥ N, c_low ≤ (f n : ℚ) / (n : ℚ)) ∧
      (∀ B : Set ℕ, AvoidsRatio2GP B →
        ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
          (((Finset.Icc 1 n).filter (· ∈ B)).card : ℚ) / (2 * (n : ℚ)) ≤ c_high + ε) := by
  refine ⟨429 / 1000, 3 / 7, by norm_num, ⟨10 ^ 12, fun n hn => f_div_ge_429_1000 hn⟩, ?_⟩
  intro B hB ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / (7 * ε))
  have h8_ge : (J : ℚ) ≤ (8 : ℚ) ^ (J + 1) := by exact_mod_cast le_eight_pow_succ J
  have hterm1 : 1 / (14 * (8 : ℚ) ^ (J + 1)) ≤ ε / 2 := by
    have h1 : 1 / (7 * ε) < (8 : ℚ) ^ (J + 1) := lt_of_lt_of_le hJ h8_ge
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((J + 1 : ℕ) : ℚ) / (2 * ε))
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  have hN₀_le : (N₀ : ℚ) ≤ (n : ℚ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hterm2 : ((J + 1 : ℕ) : ℚ) / (4 * (n : ℚ)) ≤ ε / 2 := by
    have h1 : ((J + 1 : ℕ) : ℚ) / (2 * ε) < (n : ℚ) := lt_of_lt_of_le hN₀ hN₀_le
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hB_le := card_avoidsRatio2GP_le B hB n J
  rw [div_le_iff₀ (by positivity)]
  have halg :
      (3 / 7 + 1 / (14 * (8 : ℚ) ^ (J + 1)) + ((J + 1 : ℕ) : ℚ) / (4 * (n : ℚ))) * (2 * (n : ℚ)) =
        (1 - (1 - (1 : ℚ) / (8 : ℚ) ^ (J + 1)) / 7) * (n : ℚ) + ((J + 1 : ℕ) : ℚ) / 2 := by
    field_simp; ring
  nlinarith

end
end YTA0005

