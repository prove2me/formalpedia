-- Prove2me | solution 1 for GaussTesting.Supplement.theorem_9_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:24:28.259806+00:00
-- url     : https://prove2.me/submissions/45b988a6-ba74-4abf-bcaa-45fce78c7f45

import Definitions.hex_22.hex_f4.Def_GaussTesting_Supplement_IsCopyTester

open GaussTesting
open Supplement

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section CS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Cauchy–Schwarz for a positive operator. -/
lemma g93_cs (M : E →L[ℂ] E) (hM : M.IsPositive) (u v : E) :
    ‖inner ℂ u (M v)‖ ^ 2 ≤ (inner ℂ u (M u)).re * (inner ℂ v (M v)).re := by
  set w := inner ℂ u (M v) with hw
  set A := (inner ℂ u (M u)).re
  set B := (inner ℂ v (M v)).re
  have hA : 0 ≤ A := hM.re_inner_nonneg_right u
  have hB : 0 ≤ B := hM.re_inner_nonneg_right v
  have hsym : inner ℂ v (M u) = (starRingEnd ℂ) w := by
    rw [hw, ← hM.inner_left_eq_inner_right, inner_conj_symm]
  have hww : (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq : ∀ t : ℝ, 0 ≤ (‖w‖ ^ 2 * B) * (t * t) + (-2 * ‖w‖ ^ 2) * t + A := by
    intro t
    set c : ℂ := (t : ℂ) * -(starRingEnd ℂ) w with hc
    have h := hM.re_inner_nonneg_right (u + c • v)
    have key : inner ℂ (u + c • v) (M (u + c • v)) = inner ℂ u (M u) + c * w +
        (starRingEnd ℂ c) * (starRingEnd ℂ w) + (starRingEnd ℂ c) * c * inner ℂ v (M v) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_smul_right, hsym, ← hw]
      ring
    have k1 : c * w = ((-(t * ‖w‖ ^ 2) : ℝ) : ℂ) := by
      rw [hc]; push_cast
      rw [show (t : ℂ) * -(starRingEnd ℂ) w * w = -(t : ℂ) * ((starRingEnd ℂ) w * w) by ring, hww]
      push_cast; ring
    have k2 : (starRingEnd ℂ c) * (starRingEnd ℂ w) = ((-(t * ‖w‖ ^ 2) : ℝ) : ℂ) := by
      rw [hc, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj]
      rw [show (t : ℂ) * -w * (starRingEnd ℂ) w = -(t : ℂ) * ((starRingEnd ℂ) w * w) by ring, hww]
      push_cast; ring
    have k3 : (starRingEnd ℂ c) * c = ((t * t * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [hc, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj]
      rw [show (t : ℂ) * -w * ((t : ℂ) * -(starRingEnd ℂ) w) = (t : ℂ) * t * ((starRingEnd ℂ) w * w)
        by ring, hww]
      push_cast; ring
    rw [key, k1, k2, k3] at h
    simp only [map_add, RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul] at h
    nlinarith [h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]
    have := mul_nonneg hA hB
    simpa using this
  · have hpos : 0 < ‖w‖ ^ 2 := by positivity
    nlinarith [hd]

end CS

lemma g93_alg (A B δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hA : 1 - δ ≤ A) (hA1 : A ≤ 1)
    (hB0 : 0 ≤ B) (hB : B ≤ δ) :
    Real.sqrt (A * B) + Real.sqrt ((1 - A) * (1 - B)) ≤ 2 * Real.sqrt (δ * (1 - δ)) := by
  have hA0 : 0 ≤ A := by linarith
  have hA1' : 0 ≤ 1 - A := by linarith
  have hB1' : 0 ≤ 1 - B := by linarith
  set x := Real.sqrt A
  set x' := Real.sqrt (1 - A)
  set y := Real.sqrt B
  set y' := Real.sqrt (1 - B)
  set c := Real.sqrt (1 - δ)
  set s := Real.sqrt δ
  have hx2 : x ^ 2 = A := Real.sq_sqrt hA0
  have hx'2 : x' ^ 2 = 1 - A := Real.sq_sqrt hA1'
  have hy2 : y ^ 2 = B := Real.sq_sqrt hB0
  have hy'2 : y' ^ 2 = 1 - B := Real.sq_sqrt hB1'
  have hc2 : c ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = δ := Real.sq_sqrt hδ0
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx'0 : 0 ≤ x' := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy'0 : 0 ≤ y' := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hxc : c ≤ x := Real.sqrt_le_sqrt hA
  have hx's : x' ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hys : y ≤ s := Real.sqrt_le_sqrt hB
  have hy'c : c ≤ y' := Real.sqrt_le_sqrt (by linarith)
  have hcs : s ≤ c := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_mul hA0, Real.sqrt_mul hA1', Real.sqrt_mul hδ0]
  have hdiff : c * c - s * s ≤ x * y' - x' * y := by
    have h1 : c * c ≤ x * y' := mul_le_mul hxc hy'c hc0 hx0
    have h2 : x' * y ≤ s * s := mul_le_mul hx's hys hy0 hs0
    linarith
  have hcs2 : 0 ≤ c * c - s * s := by nlinarith
  have hid : (x * y + x' * y') ^ 2 + (x * y' - x' * y) ^ 2 = 1 := by
    have : (x * y + x' * y') ^ 2 + (x * y' - x' * y) ^ 2 = (x ^ 2 + x' ^ 2) * (y ^ 2 + y' ^ 2) := by
      ring
    rw [this, hx2, hx'2, hy2, hy'2]; ring
  have hsq : (x * y + x' * y') ^ 2 ≤ (2 * (s * c)) ^ 2 := by
    have h3 : (c * c - s * s) ^ 2 ≤ (x * y' - x' * y) ^ 2 := pow_le_pow_left₀ hcs2 hdiff 2
    have h4 : (2 * (s * c)) ^ 2 = 1 - (c * c - s * s) ^ 2 := by
      have : (2 * (s * c)) ^ 2 + (c * c - s * s) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
      rw [hc2, hs2] at this
      nlinarith [this]
    rw [h4]
    linarith
  have h5 : 0 ≤ x * y + x' * y' := by positivity
  have h6 : 0 ≤ 2 * (s * c) := by positivity
  exact (pow_le_pow_iff_left₀ h5 h6 (by norm_num)).mp hsq

section Hel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma g93_helstrom (M : E →L[ℂ] E) (hM : M.IsPositive) (hM1 : (1 - M).IsPositive) (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hacc : 1 - δ ≤ (inner ℂ u (M u)).re) (hrej : (inner ℂ v (M v)).re ≤ δ) :
    ‖inner ℂ u v‖ ≤ 2 * Real.sqrt (δ * (1 - δ)) := by
  set A := (inner ℂ u (M u)).re
  set B := (inner ℂ v (M v)).re
  have huu : (inner ℂ u u).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hvv : (inner ℂ v v).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hA' : (inner ℂ u ((1 - M) u)).re = 1 - A := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
      Complex.sub_re, huu]
    rfl
  have hB' : (inner ℂ v ((1 - M) v)).re = 1 - B := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
      Complex.sub_re, hvv]
    rfl
  have hA1 : A ≤ 1 := by
    have h0 : 0 ≤ (inner ℂ u ((1 - M) u)).re := hM1.re_inner_nonneg_right u
    rw [hA'] at h0
    linarith
  have hB0 : 0 ≤ B := hM.re_inner_nonneg_right v
  have hsplit : inner ℂ u v = inner ℂ u (M v) + inner ℂ u ((1 - M) v) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right]
    ring
  have c1 := g93_cs M hM u v
  have c2 := g93_cs (1 - M) hM1 u v
  rw [hA'] at c2
  rw [hB'] at c2
  have e1 : ‖inner ℂ u (M v)‖ ≤ Real.sqrt (A * B) := Real.le_sqrt_of_sq_le c1
  have e2 : ‖inner ℂ u ((1 - M) v)‖ ≤ Real.sqrt ((1 - A) * (1 - B)) := Real.le_sqrt_of_sq_le c2
  calc ‖inner ℂ u v‖ ≤ ‖inner ℂ u (M v)‖ + ‖inner ℂ u ((1 - M) v)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ Real.sqrt (A * B) + Real.sqrt ((1 - A) * (1 - B)) := add_le_add e1 e2
    _ ≤ 2 * Real.sqrt (δ * (1 - δ)) := g93_alg A B δ hδ0 hδ hacc hA1 hB0 hrej

end Hel

section TP

variable {ι : Type*}

lemma g93_prod_tsum (f : ι → ℂ) (hf : Summable fun i => ‖f i‖) :
    ∀ N : ℕ, (Summable fun x : Fin N → ι => ‖∏ j, f (x j)‖) ∧
      ∑' x : Fin N → ι, ∏ j, f (x j) = (∑' i, f i) ^ N
  | 0 => by
    constructor
    · exact (summable_of_hasFiniteSupport (Set.toFinite _))
    · simp
  | N + 1 => by
    obtain ⟨ih1, ih2⟩ := g93_prod_tsum f hf N
    have hprod : ∀ (i : ι) (y : Fin N → ι),
        ∏ j, f ((Fin.consEquiv (fun _ : Fin (N + 1) => ι)) (i, y) j) = f i * ∏ j, f (y j) := by
      intro i y
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    constructor
    · rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => ι)).summable_iff]
      have := hf.mul_norm ih1
      refine this.congr (fun p => ?_)
      simp only [Function.comp_apply, hprod, norm_mul]
    · rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => ι)).tsum_eq]
      simp only [hprod]
      rw [← tsum_mul_tsum_of_summable_norm hf ih1, ih2, pow_succ, mul_comm]

lemma g93_inner_tpow (N : ℕ) (u v : Ell2 ι) :
    inner ℂ (tpow N u) (tpow N v) = (inner ℂ u v) ^ N := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hf : Summable fun i => ‖inner ℂ (u i) (v i)‖ := by
    have hu := (memℓp_two_iff _).1 u.2
    have hv := (memℓp_two_iff _).1 v.2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) ((hu.add hv).div_const 2)
    rw [RCLike.inner_apply', norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖(u : ι → ℂ) i‖ - ‖(v : ι → ℂ) i‖)]
  have key : ∀ x : Fin N → ι, inner ℂ ((tpow N u : (Fin N → ι) → ℂ) x)
      ((tpow N v : (Fin N → ι) → ℂ) x) = ∏ j, inner ℂ (u (x j)) (v (x j)) := by
    intro x
    simp only [tpow, RCLike.inner_apply', map_prod, ← Finset.prod_mul_distrib]
  simp only [key]
  exact (g93_prod_tsum _ hf N).2

end TP

section States

variable {ι : Type*}

/-- the interpolating states `√(1-s²) A + s B` -/
noncomputable def g93_psi (A B : Ell2 ι) (s : ℝ) : Ell2 ι :=
  ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) • A + ((s : ℝ) : ℂ) • B

lemma g93_inner_left (A B φ : Ell2 ι) (s : ℝ) :
    inner ℂ φ (g93_psi A B s) = ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) * inner ℂ φ A +
      ((s : ℝ) : ℂ) * inner ℂ φ B := by
  unfold g93_psi
  rw [inner_add_right, inner_smul_right, inner_smul_right]

lemma g93_inner_psi (A B : Ell2 ι) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : inner ℂ A B = 0)
    (a b : ℝ) :
    inner ℂ (g93_psi A B a) (g93_psi A B b) =
      ((Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b : ℝ) : ℂ) := by
  have hAA : inner ℂ A A = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hA]; simp
  have hBB : inner ℂ B B = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hB]; simp
  have hBA : inner ℂ B A = 0 := by
    rw [← inner_conj_symm, hAB, map_zero]
  unfold g93_psi
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hAA, hBB, hAB,
    hBA, Complex.conj_ofReal]
  push_cast
  ring

lemma g93_norm (A B : Ell2 ι) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : inner ℂ A B = 0)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ^ 2 ≤ 1) : ‖g93_psi A B s‖ = 1 := by
  have h := g93_inner_psi A B hA hB hAB s s
  rw [← Real.sqrt_mul (by linarith), Real.sqrt_mul_self (by linarith)] at h
  have h2 : ‖g93_psi A B s‖ ^ 2 = 1 := by
    have := congrArg Complex.re h
    rw [inner_self_eq_norm_sq_to_K] at this
    simp only [Complex.ofReal_re] at this
    have e : ((‖g93_psi A B s‖ : ℂ) ^ 2).re = ‖g93_psi A B s‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← e]
    simpa [sq] using this
  have h3 : 0 ≤ ‖g93_psi A B s‖ := norm_nonneg _
  nlinarith [h2, h3]

lemma g93_pdist_A (A B : Ell2 ι) (hA : ‖A‖ = 1) (hAB : inner ℂ A B = 0) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ^ 2 ≤ 1) : pdist (g93_psi A B s) A = s := by
  unfold pdist
  have hAA : inner ℂ A A = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hA]; simp
  rw [g93_inner_left, hAA, hAB, mul_one, mul_zero, add_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  rw [show 1 - (1 - s ^ 2) = s ^ 2 by ring, Real.sqrt_sq hs0]

lemma g93_pdist_ge (A B φ : Ell2 ι) (hpair : ‖inner ℂ A φ‖ + ‖inner ℂ B φ‖ ≤ 1) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ^ 2 ≤ 1 / 2) : s ≤ pdist (g93_psi A B s) φ := by
  unfold pdist
  have hc : s ≤ Real.sqrt (1 - s ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hc0 : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
  have hφA : ‖inner ℂ φ A‖ = ‖inner ℂ A φ‖ := by rw [← inner_conj_symm, Complex.norm_conj]
  have hφB : ‖inner ℂ φ B‖ = ‖inner ℂ B φ‖ := by rw [← inner_conj_symm, Complex.norm_conj]
  have hle : ‖inner ℂ φ (g93_psi A B s)‖ ≤ Real.sqrt (1 - s ^ 2) := by
    rw [g93_inner_left]
    calc ‖((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) * inner ℂ φ A + ((s : ℝ) : ℂ) * inner ℂ φ B‖
        ≤ Real.sqrt (1 - s ^ 2) * ‖inner ℂ A φ‖ + s * ‖inner ℂ B φ‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hc0, abs_of_nonneg hs0, hφA, hφB]
      _ ≤ Real.sqrt (1 - s ^ 2) * ‖inner ℂ A φ‖ + Real.sqrt (1 - s ^ 2) * ‖inner ℂ B φ‖ := by
          have := mul_le_mul_of_nonneg_right hc (norm_nonneg (inner ℂ B φ))
          linarith
      _ ≤ Real.sqrt (1 - s ^ 2) := by
          rw [← mul_add]
          calc Real.sqrt (1 - s ^ 2) * (‖inner ℂ A φ‖ + ‖inner ℂ B φ‖)
              ≤ Real.sqrt (1 - s ^ 2) * 1 := mul_le_mul_of_nonneg_left hpair hc0
            _ = _ := mul_one _
  have hsq : ‖inner ℂ φ (g93_psi A B s)‖ ^ 2 ≤ 1 - s ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [Real.sq_sqrt (by linarith)] at this
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma g93_dist (C : Set (Ell2 ι)) (A B : Ell2 ι) (hA : ‖A‖ = 1) (hAB : inner ℂ A B = 0)
    (hAC : A ∈ C) (hpair : ∀ φ ∈ C, ‖inner ℂ A φ‖ + ‖inner ℂ B φ‖ ≤ 1) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ^ 2 ≤ 1 / 2) : distTo (g93_psi A B s) C = s := by
  unfold distTo
  have hbdd : BddBelow (pdist (g93_psi A B s) '' C) := by
    refine ⟨0, ?_⟩
    rintro x ⟨φ, _, rfl⟩
    exact Real.sqrt_nonneg _
  apply le_antisymm
  · have := csInf_le hbdd ⟨A, hAC, rfl⟩
    rwa [g93_pdist_A A B hA hAB s hs0 (by linarith)] at this
  · refine le_csInf ((Set.nonempty_of_mem hAC).image _) ?_
    rintro x ⟨φ, hφ, rfl⟩
    exact g93_pdist_ge A B φ (hpair φ hφ) s hs0 hs

end States

lemma g93_final (a b δ : ℝ) (N : ℕ) (ha : 0 ≤ a) (hab : a < b) (hb2 : b ^ 2 ≤ 1 / 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hc : (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + a * b) ^ N ≤ 2 * Real.sqrt (δ * (1 - δ))) :
    Real.log (1 / δ) / (20 * (b - a) ^ 2) ≤ N := by
  set r := Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) with hr
  set c := r + a * b with hcdef
  set d := b - a with hd
  have ha2 : a ^ 2 ≤ 1 / 2 := le_trans (pow_le_pow_left₀ ha hab.le 2) hb2
  have hr2 : r ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by
    rw [hr, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hr0 : 0 ≤ r := by positivity
  have hrh : 1 / 2 ≤ r := by
    have h14 : (1 / 2 : ℝ) * (1 / 2) ≤ (1 - a ^ 2) * (1 - b ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have : (1 / 2 : ℝ) ^ 2 ≤ r ^ 2 := by rw [hr2]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hr0 (by norm_num)).mp this
  have hab0 : 0 ≤ a * b := mul_nonneg ha (by linarith)
  have habh : a * b ≤ 1 / 2 := by
    have : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab.le (by linarith)
    nlinarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hid : (1 - c) * ((1 - a * b) + r) = d ^ 2 := by
    have : (1 - c) * ((1 - a * b) + r) = (1 - a * b) ^ 2 - r ^ 2 := by rw [hcdef]; ring
    rw [this, hr2, hd]; ring
  have hur : 0 < (1 - a * b) + r := by linarith
  have hc1 : c < 1 := by
    have : 0 < (1 - c) * ((1 - a * b) + r) := by rw [hid]; positivity
    by_contra h
    push Not at h
    have : (1 - c) * ((1 - a * b) + r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hur.le
    linarith
  have hprod : 3 / 4 ≤ ((1 - a * b) + r) * c := by
    have e : ((1 - a * b) + r) * c = (1 - a * b) * (a * b) + r + r ^ 2 := by rw [hcdef]; ring
    have h1 : 0 ≤ (1 - a * b) * (a * b) := mul_nonneg (by linarith) hab0
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hrh 2
    rw [e]
    linarith
  have h1c : 1 - c ≤ 4 / 3 * d ^ 2 * c := by
    have : (1 - c) * (3 / 4) ≤ (1 - c) * (((1 - a * b) + r) * c) :=
      mul_le_mul_of_nonneg_left hprod (by linarith)
    have e : (1 - c) * (((1 - a * b) + r) * c) = d ^ 2 * c := by rw [← hid]; ring
    linarith
  set L := Real.log (1 / c) with hL
  have hLpos : 0 < L := by
    rw [hL]
    apply Real.log_pos
    rw [lt_one_div (by norm_num) hc0]
    simpa using hc1
  have hLle : L ≤ 4 / 3 * d ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / c by positivity)
    have : 1 / c - 1 = (1 - c) / c := by field_simp
    rw [this, le_div_iff₀ hc0] at h
    rw [hL]
    apply le_of_mul_le_mul_right _ hc0
    linarith
  set q := 4 * (δ * (1 - δ)) with hq
  have hq0 : 0 < q := by rw [hq]; exact mul_pos (by norm_num) (mul_pos hδ (by linarith))
  have hq1 : q ≤ 3 / 4 := by
    have h : 0 ≤ (1 / 4 - δ) * (3 / 4 - δ) := mul_nonneg (by linarith) (by linarith)
    have e : q = 3 / 4 - 4 * ((1 / 4 - δ) * (3 / 4 - δ)) := by rw [hq]; ring
    rw [e]; linarith
  have hcq : c ^ (2 * N) ≤ q := by
    have h2 : (c ^ N) ^ 2 ≤ (2 * Real.sqrt (δ * (1 - δ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hδ.le (by linarith))] at h2
    rw [pow_mul', hq]
    linarith
  have hlogq : 2 * N * Real.log c ≤ Real.log q := by
    have := Real.log_le_log (by positivity) hcq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hq7 : q ^ 7 ≤ δ := by
    have h6 : q ^ 6 ≤ (3 / 4) ^ 6 := pow_le_pow_left₀ hq0.le hq1 6
    have : q ^ 7 = q ^ 6 * q := by ring
    rw [this]
    calc q ^ 6 * q ≤ (3 / 4) ^ 6 * q := mul_le_mul_of_nonneg_right h6 hq0.le
      _ ≤ (3 / 4) ^ 6 * (4 * δ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [hq]
          have : δ * (1 - δ) ≤ δ := by nlinarith
          linarith
      _ ≤ δ := by
          have h729 : ((3 : ℝ) / 4) ^ 6 = 729 / 4096 := by norm_num
          rw [h729]
          linarith
  have hlog7 : 7 * Real.log q ≤ Real.log δ := by
    have := Real.log_le_log (by positivity) hq7
    rwa [Real.log_pow] at this
  have hLc : L = -Real.log c := by rw [hL, one_div, Real.log_inv]
  have hlogδ : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  rw [div_le_iff₀ (by positivity), hlogδ]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 := mul_le_mul_of_nonneg_left hLle hN
  have hNL : (N : ℝ) * L = -((N : ℝ) * Real.log c) := by rw [hLc]; ring
  have hNd : 0 ≤ (N : ℝ) * d ^ 2 := by positivity
  have e2 : (N : ℝ) * (4 / 3 * d ^ 2) = 4 / 3 * ((N : ℝ) * d ^ 2) := by ring
  have e3 : 2 * (N : ℝ) * Real.log c = 2 * ((N : ℝ) * Real.log c) := by ring
  have e4 : (N : ℝ) * (20 * d ^ 2) = 20 * ((N : ℝ) * d ^ 2) := by ring
  rw [e3] at hlogq
  rw [e2] at h1
  rw [e4]
  linarith

/-- **Theorem 9.3 (Lower bound master theorem).** -/
theorem solution {ι : Type*} (C : Set (Ell2 ι)) (hC : ∀ φ ∈ C, ‖φ‖ = 1)
    (A B : Ell2 ι) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : inner ℂ A B = 0) (hAC : A ∈ C)
    (hpair : ∀ φ ∈ C, ‖inner ℂ A φ‖ + ‖inner ℂ B φ‖ ≤ 1)
    (εA εB δ : ℝ) (hεA : 0 ≤ εA) (hεAB : εA < εB) (hεB : εB ≤ 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ ψA ψB : Ell2 ι, ‖ψA‖ = 1 ∧ ‖ψB‖ = 1 ∧ distTo ψA C ≤ εA ∧ εB ≤ distTo ψB C ∧
      ∀ (N : ℕ) (M : Ell2 (Fin N → ι) →L[ℂ] Ell2 (Fin N → ι)), M.IsPositive → (1 - M).IsPositive →
        1 - δ ≤ copyAccept M ψA → copyAccept M ψB ≤ δ →
        Real.log (1 / δ) / (20 * (εB - εA) ^ 2) ≤ N := by
  have hb0 : 0 ≤ εB := by linarith
  have hb2 : εB ^ 2 ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ hb0 hεB 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h
    simpa using h
  have ha2 : εA ^ 2 ≤ 1 / 2 := by nlinarith
  refine ⟨g93_psi A B εA, g93_psi A B εB, g93_norm A B hA hB hAB εA hεA (by linarith),
    g93_norm A B hA hB hAB εB hb0 (by linarith),
    le_of_eq (g93_dist C A B hA hAB hAC hpair εA hεA ha2),
    ge_of_eq (g93_dist C A B hA hAB hAC hpair εB hb0 hb2), ?_⟩
  intro N M hM hM1 hacc hrej
  have hunit : ∀ ψ : Ell2 ι, ‖ψ‖ = 1 → ‖tpow N ψ‖ = 1 := by
    intro ψ hψ
    have h := g93_inner_tpow N ψ ψ
    have hψψ : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
    rw [hψψ, one_pow, inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖tpow N ψ‖ ^ 2 = 1 := by
      have := congrArg Complex.re h
      simpa [← Complex.ofReal_pow] using this
    have h3 : 0 ≤ ‖tpow N ψ‖ := norm_nonneg _
    nlinarith
  have hel := g93_helstrom M hM hM1 (tpow N (g93_psi A B εA)) (tpow N (g93_psi A B εB))
    (hunit _ (g93_norm A B hA hB hAB εA hεA (by linarith)))
    (hunit _ (g93_norm A B hA hB hAB εB hb0 (by linarith))) δ hδ.le (by linarith) hacc hrej
  rw [g93_inner_tpow, g93_inner_psi A B hA hB hAB, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hel
  exact g93_final εA εB δ N hεA hεAB hb2 hδ hδ' hel
