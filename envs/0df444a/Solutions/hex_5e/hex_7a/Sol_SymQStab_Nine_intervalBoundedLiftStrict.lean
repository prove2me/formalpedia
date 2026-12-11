-- Prove2me | solution 1 for SymQStab.Nine.intervalBoundedLiftStrict
-- status  : ACCEPTED   (disprove)
-- author  : @もち
-- created : 2026-12-11T03:59:20.008195+00:00
-- url     : https://prove2.me/submissions/fc44276d-7719-403e-8a20-d0d034fd0532

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_38.hex_df.Thm_SymQStab_Nine_sqStrictConvex

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma chi_mul {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∀ U : Finset (Fin N), (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then 1 else -1) else 1 := by
    intro U
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [hs, ht, Finset.mem_symmDiff] <;> cases x i <;> norm_num

private lemma expect_chi {N : ℕ} (U : Finset (Fin N)) :
    expect (chi U) = if U = ∅ then 1 else 0 := by
  unfold expect chi
  have h1 : ∀ x : Fin N → Bool, (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then (1 : ℝ) else -1) else 1 := by
    intro x
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if i ∈ U then (if b then (1 : ℝ) else -1) else 1)).symm
  rw [hps]
  by_cases hU : U = ∅
  · subst hU
    simp only [Finset.notMem_empty, ↓reduceIte, Fintype.sum_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    norm_num
  · rw [if_neg hU]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have hzero : (∏ j : Fin N, ∑ b : Bool, if j ∈ U then (if b then (1 : ℝ) else -1) else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, Fintype.sum_bool]
    rw [hzero, zero_div]

private lemma expect_chi_mul {N : ℕ} (S T : Finset (Fin N)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have hsd : ∀ A B : Finset (Fin N), (symmDiff A B = ∅ ↔ A = B) := by
    intro A B; simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_or, not_and, Classical.not_not]; exact forall_congr' fun _ => by tauto
  simp_rw [chi_mul, expect_chi, hsd]

private lemma sum_chi_mul_chi {N : ℕ} (x y : Fin N → Bool) :
    ∑ S : Finset (Fin N), chi S x * chi S y = if x = y then (2 : ℝ) ^ N else 0 := by
  have h1 : ∀ S : Finset (Fin N), chi S x * chi S y =
      ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  simp_rw [h1]
  have hpow : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := by
    ext S; simp
  rw [← hpow, ← Finset.prod_one_add]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · rw [if_neg hxy]
    have hne : ∃ i, x i ≠ y i := by by_contra h; push_neg at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma walsh_expansion {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    f x = ∑ S : Finset (Fin N), fc f S * chi S x := by
  unfold fc expect
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin N → Bool,
      (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * (if x = y then (2 : ℝ) ^ N else 0) := by
    intro y
    have hmul : (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * ∑ S : Finset (Fin N), chi S x * chi S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hmul, sum_chi_mul_chi]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

private lemma noiseOp_chi {N : ℕ} (ρ : ℝ) (S : Finset (Fin N)) (x : Fin N → Bool) :
    noiseOp ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold noiseOp noiseKernel chi
  have h1 : ∀ y : Fin N → Bool,
      (∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
      ∏ i : Fin N, (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if y i then (1 : ℝ) else -1) else 1) := by
    intro y
    have hS : (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
        ∏ i : Fin N, if i ∈ S then (if y i then (1 : ℝ) else -1) else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
    rw [hS, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
    (if i ∈ S then (if b then (1 : ℝ) else -1) else 1))).symm
  rw [hps]
  have hcoord : ∀ i : Fin N,
      (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if b then (1 : ℝ) else -1) else 1)) =
      if i ∈ S then ρ * (if x i then (1 : ℝ) else -1) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [hi, hx] <;> ring
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  have hfil : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
  rw [hfil, Finset.prod_mul_distrib, Finset.prod_const]

private lemma noiseOp_walsh {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = ∑ S : Finset (Fin N), ρ ^ S.card * fc f S * chi S x := by
  have hf : f = fun y => ∑ S : Finset (Fin N), fc f S * chi S y := funext (walsh_expansion f)
  conv_lhs => rw [hf]
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : (∑ y, noiseKernel ρ x y * (fc f S * chi S y)) = fc f S * noiseOp ρ (chi S) x := by
    unfold noiseOp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hS, noiseOp_chi]
  ring

private lemma expect_sq_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => (noiseOp ρ f x) ^ 2) =
      ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 := by
  have hpow : ∀ x, (noiseOp ρ f x) ^ 2 =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma parseval_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbool : IsBoolean f) :
    ∑ S : Finset (Fin N), fc f S ^ 2 = 1 := by
  have h := expect_sq_noiseOp 1 f
  have hop1 : ∀ x, noiseOp 1 f x = f x := by
    intro x
    rw [noiseOp_walsh]
    simp only [one_pow, one_mul]
    exact (walsh_expansion f x).symm
  have hfsq : ∀ x, f x ^ 2 = 1 := fun x => by rcases hbool x with hx | hx <;> simp [hx]
  simp only [hop1, hfsq, one_pow, one_mul] at h
  have hexp1 : expect (fun _ : Fin N → Bool => (1 : ℝ)) = 1 := by
    unfold expect
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; rw [div_self h2N]
  rw [hexp1] at h
  exact h.symm

private lemma dictator_of_W1_eq_one {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbool : IsBoolean f) (hW1 : W1 f = 1) (hdeg1 : ∀ S : Finset (Fin N), S.card ≠ 1 → fc f S = 0) :
    IsDictator f := by
  have hf : ∀ x, f x = ∑ i : Fin N, fc f {i} * (if x i then 1 else -1) := by
    intro x
    rw [walsh_expansion f x]
    have hsum : ∑ S : Finset (Fin N), fc f S * chi S x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc f S * chi S x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin N) => S.card = 1)]
      have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc f S * chi S x = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [hdeg1 S (Finset.mem_filter.mp hS).2, zero_mul]
      rw [h0, add_zero]
    rw [hsum]
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc f S * chi S x =
        ∑ i : Fin N, fc f {i} * chi {i} x := by
      refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_ |>.symm
      · intro i _; simp
      · intro i _ j _ h; simpa using h
      · intro S hS
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
        exact ⟨i, Finset.mem_univ i, hi.symm⟩
      · intro i _; rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold chi; simp
  have hcoeff : ∀ i : Fin N, fc f {i} = 1 ∨ fc f {i} = -1 ∨ fc f {i} = 0 := by
    intro i
    let x₀ : Fin N → Bool := fun _ => true
    let x₁ : Fin N → Bool := fun j => if j = i then false else true
    have hdiff : f x₀ - f x₁ = 2 * fc f {i} := by
      rw [hf x₀, hf x₁, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin N,
          fc f {j} * (if x₀ j then (1 : ℝ) else -1) - fc f {j} * (if x₁ j then (1 : ℝ) else -1) =
            if j = i then 2 * fc f {i} else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [x₀, x₁]; ring
        · simp [x₀, x₁, hji]
      simp_rw [hterm]; simp
    rcases hbool x₀ with h0 | h0 <;> rcases hbool x₁ with h1 | h1 <;> rw [h0, h1] at hdiff
    · right; right; linarith
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  have hex : ∃ i : Fin N, fc f {i} = 1 ∨ fc f {i} = -1 := by
    by_contra hno; push_neg at hno
    have h0 : ∀ i : Fin N, fc f {i} = 0 := fun i => by
      rcases hcoeff i with h | h | h
      · exact absurd h (hno i).1
      · exact absurd h (hno i).2
      · exact h
    unfold W1 at hW1
    simp [h0] at hW1
  obtain ⟨i, hi⟩ := hex
  have hother : ∀ j : Fin N, j ≠ i → fc f {j} = 0 := by
    intro j hji
    by_contra hj0
    have hi1 : fc f {i} ^ 2 = 1 := by rcases hi with h | h <;> simp [h]
    have hj1 : fc f {j} ^ 2 = 1 := by
      rcases hcoeff j with h | h | h
      · simp [h]
      · simp [h]
      · exact absurd h hj0
    have hge2 : (2 : ℝ) ≤ W1 f := by
      unfold W1
      have hle : fc f {i} ^ 2 + fc f {j} ^ 2 ≤ ∑ k : Fin N, fc f {k} ^ 2 := by
        have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (fc f {k}))
        rw [Finset.sum_pair hji.symm] at hsum2
        exact hsum2
      linarith
    linarith
  refine ⟨i, ?_⟩
  rcases hi with hi1 | hi1
  · left; intro x; rw [hf x, Finset.sum_eq_single i]
    · simp [hi1]
    · intro j _ hji; simp [hother j hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · right; intro x; rw [hf x, Finset.sum_eq_single i]
    · simp [hi1]
    · intro j _ hji; simp [hother j hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'

private lemma q2_boolean_strict {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hbool : IsBoolean f) (hndict : ¬ IsDictator f)
    (hρ_pos : 0 < |ρ|) (hρ_lt : |ρ| < 1) :
    expect (fun x => Sq 2 (noiseOp ρ f x)) < Sq 2 |ρ| := by
  have hsq2 : ∀ t : ℝ, Sq 2 t = (1 + t ^ 2) / 2 := fun t => by unfold Sq; norm_num [Real.rpow_two]; ring
  simp_rw [hsq2]
  have hexp : expect (fun x => (1 + noiseOp ρ f x ^ 2) / 2) =
      (1 + expect (fun x => noiseOp ρ f x ^ 2)) / 2 := by
    unfold expect
    rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; field_simp
  rw [hexp, sq_abs]
  suffices hlt : expect (fun x => noiseOp ρ f x ^ 2) < ρ ^ 2 by linarith
  rw [expect_sq_noiseOp]
  have hfc0 : fc f ∅ = 0 := by
    unfold fc expect chi
    have hb : ∑ x, f x = 0 := hbal
    simp [hb]
  have hpars := parseval_boolean hbool
  have hle : ∀ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 ≤ ρ ^ 2 * fc f S ^ 2 := by
    intro S
    by_cases hS0 : S = ∅
    · subst hS0; simp [hfc0]
    · have hcard : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
      have hρ2 : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ_lt]
      have hρ0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      have hpow : ρ ^ (2 * S.card) ≤ ρ ^ 2 := by
        rw [pow_mul]
        simpa using pow_le_pow_of_le_one hρ0 hρ2.le hcard
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hsum_le : ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 ≤ ρ ^ 2 := by
    calc ∑ S, ρ ^ (2 * S.card) * fc f S ^ 2
        ≤ ∑ S, ρ ^ 2 * fc f S ^ 2 := Finset.sum_le_sum fun S _ => hle S
      _ = ρ ^ 2 * ∑ S, fc f S ^ 2 := by rw [← Finset.mul_sum]
      _ = ρ ^ 2 := by rw [hpars, mul_one]
  by_contra hge
  push_neg at hge
  have heq : ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 =
      ∑ S : Finset (Fin N), ρ ^ 2 * fc f S ^ 2 := by
    have : ∑ S : Finset (Fin N), ρ ^ 2 * fc f S ^ 2 = ρ ^ 2 := by
      rw [← Finset.mul_sum, hpars, mul_one]
    linarith
  have hterm : ∀ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 = ρ ^ 2 * fc f S ^ 2 :=
    fun S => (Finset.sum_eq_sum_iff_of_le (fun T _ => hle T)).mp heq S (Finset.mem_univ S)
  have hdeg1 : ∀ S : Finset (Fin N), S.card ≠ 1 → fc f S = 0 := by
    intro S hS1
    by_cases hS0 : S = ∅
    · subst hS0; exact hfc0
    · have hcard2 : 2 ≤ S.card := by
        have : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
        omega
      have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hρ_pos)
      have hρ2_lt1 : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ_lt]
      have hpow_lt : ρ ^ (2 * S.card) < ρ ^ 2 := by
        rw [pow_mul]
        simpa using pow_lt_pow_right_of_lt_one₀ hρ2_pos hρ2_lt1 hcard2
      have hS := hterm S
      by_contra hne
      have hsq_pos : 0 < fc f S ^ 2 := sq_pos_of_ne_zero hne
      nlinarith
  have hW1 : W1 f = 1 := by
    unfold W1
    rw [← hpars]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin N) => S.card = 1)]
    have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc f S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by rw [hdeg1 S (Finset.mem_filter.mp hS).2]; norm_num
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i _ j _ h; simpa using h
    · intro S hS
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
      exact ⟨i, Finset.mem_univ i, hi.symm⟩
    · intro i _; rfl
  exact hndict (dictator_of_W1_eq_one hbool hW1 hdeg1)

theorem solution :
    ¬ (∀ (q : ℝ), 1 < q → StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q) →
      (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
        IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
        expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) →
      ((∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
        IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
        expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) ∧
       (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
        IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
        (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)))) := by
  intro h
  have h2_res := h 2 (by norm_num) (SymQStab.Nine.sqStrictConvex 2 (by norm_num))
    (fun N f ρ hbal hbool hndict hpos hlt => q2_boolean_strict hbal hbool hndict hpos hlt)
  let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1 else -1
  have hbal : IsBalanced f := by
    unfold IsBalanced
    have hu : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ => true, fun _ => false} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · right; ext i; rw [Fin.eq_zero i]; exact hx
      · left; ext i; rw [Fin.eq_zero i]; exact hx
    rw [hu, Finset.sum_pair (by intro heq; have := congr_fun heq 0; simp at this)]
    simp [f]
  have hbdd : IsBounded f := fun x => by dsimp [f]; cases x 0 <;> norm_num
  have hdict : IsDictator f := ⟨0, Or.inl fun _ => rfl⟩
  have hlt := h2_res.1 1 f (1 / 2) hbal hbdd (by norm_num) (by norm_num)
  have heq := (h2_res.2 1 f (1 / 2) hbal hbdd (by norm_num) (by norm_num)).mpr hdict
  linarith
