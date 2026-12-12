-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P07.trace_young
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:46:54.496622+00:00
-- url     : https://prove2.me/submissions/e554eb12-e5b7-4be3-b6f6-3a4fbfd7bf72

import Definitions.hex_a9.hex_94.Def_QAlgorithms_Papers_Independent_Intakenext100_P07

noncomputable section

open Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Intakenext100.P07

namespace TraceYoung

variable {I : Type*} [Fintype I] [DecidableEq I]

private def realDiag (a : I → ℝ) : paperMat I :=
  diagonal fun i => (a i : ℂ)

private def spectralForm (U : unitary (paperMat I)) (a : I → ℝ) : paperMat I :=
  (U : paperMat I) * realDiag a * star (U : paperMat I)

private lemma spectral_form_eq {M : paperMat I} (h : M.IsHermitian) :
    M = spectralForm h.eigenvectorUnitary h.eigenvalues := by
  exact h.spectral_theorem

private lemma paper_power_spectral_form {M : paperMat I} (h : M.IsHermitian) (p : ℝ) :
    paperPower M p = spectralForm h.eigenvectorUnitary
      (fun i => if h.eigenvalues i = 0 then 0 else h.eigenvalues i ^ p) := by
  rw [paperPower, h.cfc_eq, IsHermitian.cfc]
  rfl

private lemma power_at_ne_zero (a p : ℝ) (hp : p ≠ 0) :
    (if a = 0 then 0 else a ^ p) = a ^ p := by
  by_cases ha : a = 0 <;> simp [ha, Real.zero_rpow hp]

private lemma trace_spectral_form (U : unitary (paperMat I)) (a : I → ℝ) :
    (spectralForm U a).trace.re = ∑ i, a i := by
  have hU : star (U : paperMat I) * (U : paperMat I) = 1 := Unitary.coe_star_mul_self U
  rw [spectralForm, Matrix.trace_mul_cycle, hU, one_mul, realDiag, Matrix.trace_diagonal]
  exact map_sum Complex.reAddGroupHom (fun i => (a i : ℂ)) Finset.univ

private def overlap (W : paperMat I) (i j : I) : ℝ := Complex.normSq (W i j)

omit [Fintype I] [DecidableEq I] in
private lemma overlap_nonneg (W : paperMat I) (i j : I) : 0 ≤ overlap W i j :=
  Complex.normSq_nonneg _

omit [Fintype I] [DecidableEq I] in
private lemma overlap_eq_zero (W : paperMat I) (i j : I) :
    overlap W i j = 0 ↔ W i j = 0 := Complex.normSq_eq_zero

private lemma overlap_row (W : unitary (paperMat I)) (i : I) :
    ∑ j, overlap (W : paperMat I) i j = 1 := by
  have h := congrArg (fun A : paperMat I => (A i i).re) (Unitary.coe_mul_star_self W)
  simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, overlap,
    Matrix.one_apply_eq, Complex.one_re] using h

private lemma overlap_col (W : unitary (paperMat I)) (j : I) :
    ∑ i, overlap (W : paperMat I) i j = 1 := by
  have h := congrArg (fun A : paperMat I => (A j j).re) (Unitary.coe_star_mul_self W)
  simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum,
    Complex.ofReal_re, overlap, Matrix.one_apply_eq, Complex.one_re] using h

private lemma trace_diagonal_product (W : paperMat I) (a b : I → ℝ) :
    (realDiag a * W * realDiag b * star W).trace.re =
      ∑ i, ∑ j, overlap W i j * (a i * b j) := by
  change Complex.reAddGroupHom (∑ i, (realDiag a * W * realDiag b * star W) i i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [realDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Complex.star_def]
  have h : (a i : ℂ) * W i j * (b j : ℂ) * conj (W i j) =
      (W i j * conj (W i j)) * ((a i : ℂ) * (b j : ℂ)) := by ring
  rw [h, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

private lemma trace_spectral_product (U V : unitary (paperMat I)) (a b : I → ℝ) :
    (spectralForm U a * spectralForm V b).trace.re =
      ∑ i, ∑ j, overlap (↑(star U * V) : paperMat I) i j * (a i * b j) := by
  let W : paperMat I := star (U : paperMat I) * (V : paperMat I)
  change _ = ∑ i, ∑ j, overlap W i j * (a i * b j)
  rw [← trace_diagonal_product, spectralForm, spectralForm]
  have h : ((U : paperMat I) * realDiag a * star (U : paperMat I)) *
      ((V : paperMat I) * realDiag b * star (V : paperMat I)) =
      (U : paperMat I) * ((realDiag a * W * realDiag b) * star (V : paperMat I)) := by
    simp only [W, mul_assoc]
  rw [h, ← mul_assoc (U : paperMat I), Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm (star (V : paperMat I) * (U : paperMat I))]
  rw [show star W = star (V : paperMat I) * (U : paperMat I) by simp only [W, star_mul, star_star]]

private lemma mixed_spectral_left (U V : unitary (paperMat I)) (a : I → ℝ) :
    star (U : paperMat I) * spectralForm U a * (V : paperMat I) =
      realDiag a * (↑(star U * V) : paperMat I) := by
  have hU : star (U : paperMat I) * (U : paperMat I) = 1 := Unitary.coe_star_mul_self U
  change star (U : paperMat I) * spectralForm U a * (V : paperMat I) =
    realDiag a * (star (U : paperMat I) * (V : paperMat I))
  simp only [spectralForm, ← mul_assoc, hU, one_mul]

private lemma mixed_spectral_right (U V : unitary (paperMat I)) (b : I → ℝ) :
    star (U : paperMat I) * spectralForm V b * (V : paperMat I) =
      (↑(star U * V) : paperMat I) * realDiag b := by
  have hV : star (V : paperMat I) * (V : paperMat I) = 1 := Unitary.coe_star_mul_self V
  change star (U : paperMat I) * spectralForm V b * (V : paperMat I) =
    (star (U : paperMat I) * (V : paperMat I)) * realDiag b
  simp only [spectralForm, mul_assoc, hV, mul_one]

private lemma spectral_form_eq_iff (U V : unitary (paperMat I)) (a b : I → ℝ) :
    spectralForm U a = spectralForm V b ↔
      ∀ i j, overlap (↑(star U * V) : paperMat I) i j ≠ 0 → a i = b j := by
  let W : paperMat I := ↑(star U * V)
  have hentry : realDiag a * W = W * realDiag b ↔
      ∀ i j, overlap W i j ≠ 0 → a i = b j := by
    constructor
    · intro h i j hw
      have hne : W i j ≠ 0 := mt (overlap_eq_zero W i j).mpr hw
      have hij := congrArg (fun A : paperMat I => A i j) h
      simp only [realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      rw [mul_comm (W i j) ↑(b j)] at hij
      exact Complex.ofReal_injective ((mul_eq_mul_right_iff.mp hij).resolve_right hne)
    · intro h
      ext i j
      simp only [realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hw : overlap W i j = 0
      · rw [(overlap_eq_zero W i j).mp hw, zero_mul, mul_zero]
      · rw [h i j hw, mul_comm]
  rw [← hentry, mixed_spectral_left U V a |>.symm, mixed_spectral_right U V b |>.symm]
  constructor
  · intro h
    rw [h]
  · intro h
    have hU : (U : paperMat I) * star (U : paperMat I) = 1 := Unitary.coe_mul_star_self U
    have hV : (V : paperMat I) * star (V : paperMat I) = 1 := Unitary.coe_mul_star_self V
    have cancel (A : paperMat I) :
        (U : paperMat I) * (star (U : paperMat I) * A * (V : paperMat I)) *
          star (V : paperMat I) = A := by
      calc
        _ = ((U : paperMat I) * star (U : paperMat I)) * A *
            ((V : paperMat I) * star (V : paperMat I)) := by simp only [mul_assoc]
        _ = A := by rw [hU, hV, one_mul, mul_one]
    simpa only [cancel] using
      congrArg (fun A : paperMat I => (U : paperMat I) * A * star (V : paperMat I)) h

private lemma overlap_zero_of_supported {M N : paperMat I}
    (hM : M.IsHermitian) (hN : N.IsHermitian) (hs : paperSupported M N)
    {i j : I} (hb : hN.eigenvalues j = 0) (ha : hM.eigenvalues i ≠ 0) :
    overlap (↑(star hM.eigenvectorUnitary * hN.eigenvectorUnitary) : paperMat I) i j = 0 := by
  let U := hM.eigenvectorUnitary
  let V := hN.eigenvectorUnitary
  let W : paperMat I := ↑(star U * V)
  have hz : N *ᵥ (V : paperMat I).col j = 0 := by
    rw [hN.eigenvectorUnitary_col_eq]
    simpa [hb] using hN.mulVec_eigenvectorBasis j
  have hmz : M *ᵥ (V : paperMat I).col j = 0 := hs hz
  have hcol : (star (U : paperMat I) * M * (V : paperMat I)).col j = 0 := by
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      ← Matrix.mulVec_mulVec, hmz, Matrix.mulVec_zero]
  have hmixed : star (U : paperMat I) * M * (V : paperMat I) = realDiag hM.eigenvalues * W := by
    rw [← mixed_spectral_left U V hM.eigenvalues, ← spectral_form_eq hM]
  rw [hmixed] at hcol
  have hij := congrFun hcol i
  change (realDiag hM.eigenvalues * W) i j = 0 at hij
  rw [realDiag, Matrix.diagonal_mul] at hij
  exact (overlap_eq_zero W i j).mpr ((mul_eq_zero.mp hij).resolve_left (mod_cast ha))

private lemma reverse_scalar_young {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : q ≠ 0) (hc : 1 / p + 1 / q = 1)
    (hp0 : p ≠ 0) : a ^ p / p + b ^ q / q ≤ a * b := by
  have he : q * (1 - p) = -p := by
    field_simp [hp0, hq] at hc
    linarith
  have hv := Real.geom_mean_le_arith_mean2_weighted hp (sub_nonneg.mpr hp')
    (mul_nonneg ha hb.le) (Real.rpow_nonneg hb.le q) (show p + (1 - p) = 1 by ring)
  rw [Real.mul_rpow ha hb.le, ← Real.rpow_mul hb.le, he, mul_assoc,
    ← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero, mul_one] at hv
  have hratio : (p / q) = -(1 - p) := by
    apply (div_eq_iff hq).2
    linarith
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hp hp0.symm)
  calc
    p * (a ^ p / p + b ^ q / q) = a ^ p + (p / q) * b ^ q := by
      field_simp [hp0, hq]
    _ = a ^ p - (1 - p) * b ^ q := by rw [hratio]; ring
    _ ≤ p * (a * b) := by linarith

end TraceYoung

open TraceYoung

/-- The trace Young inequality and its reverse for supported positive semidefinite matrices. -/
theorem solution {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (M N : paperMat I) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (p q : ℝ) (hp : 0 < p) (hq : q ≠ 0) (hc : 1/p+1/q = 1) :
    (1 < p → (M*N).trace.re ≤ (paperPower M p).trace.re/p+(paperPower N q).trace.re/q) ∧
    (1 < p → ((M*N).trace.re = (paperPower M p).trace.re/p+(paperPower N q).trace.re/q ↔
      paperPower M p = paperPower N q)) ∧
    (p < 1 → paperSupported M N → (paperPower M p).trace.re/p+(paperPower N q).trace.re/q ≤
      (M*N).trace.re) := by
  let U := hM.isHermitian.eigenvectorUnitary
  let V := hN.isHermitian.eigenvectorUnitary
  let W := star U * V
  let a := hM.isHermitian.eigenvalues
  let b := hN.isHermitian.eigenvalues
  let x : I → ℝ := fun i => a i ^ p
  let y : I → ℝ := fun j => b j ^ q
  let w : I → I → ℝ := overlap (W : paperMat I)
  have ha (i : I) : 0 ≤ a i := hM.eigenvalues_nonneg i
  have hb (j : I) : 0 ≤ b j := hN.eigenvalues_nonneg j
  have hw (i j : I) : 0 ≤ w i j := overlap_nonneg _ _ _
  have hsM : M = spectralForm U a := spectral_form_eq hM.isHermitian
  have hsN : N = spectralForm V b := spectral_form_eq hN.isHermitian
  have hx : paperPower M p = spectralForm U x := by
    rw [paper_power_spectral_form hM.isHermitian]
    simp only [power_at_ne_zero _ _ hp.ne', U, a, x]
  have hy : paperPower N q = spectralForm V y := by
    rw [paper_power_spectral_form hN.isHermitian]
    simp only [power_at_ne_zero _ _ hq, V, b, y]
  have htrace : (M*N).trace.re = ∑ i, ∑ j, w i j * (a i * b j) := by
    rw [hsM, hsN]
    exact trace_spectral_product U V a b
  have hrow (i : I) : ∑ j, w i j * (x i / p) = x i / p := by
    rw [← Finset.sum_mul, show ∑ j, w i j = 1 from overlap_row W i, one_mul]
  have hcol (j : I) : ∑ i, w i j * (y j / q) = y j / q := by
    rw [← Finset.sum_mul, show ∑ i, w i j = 1 from overlap_col W j, one_mul]
  have hweights : (paperPower M p).trace.re/p+(paperPower N q).trace.re/q =
      ∑ i, ∑ j, w i j * (x i / p + y j / q) := by
    rw [hx, hy, trace_spectral_form, trace_spectral_form]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_div, hrow]
    rw [Finset.sum_comm (f := fun i j => w i j * (y j / q))]
    simp only [hcol]
  have conjExp (hp1 : 1 < p) : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp1, by simpa only [one_div] using hc⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hp1
    rw [htrace, hweights]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (Real.young_inequality_of_nonneg (ha i) (hb j) (conjExp hp1)) (hw i j)
  · intro hp1
    have hcompare (i j : I) : a i * b j ≤ x i / p + y j / q :=
      Real.young_inequality_of_nonneg (ha i) (hb j) (conjExp hp1)
    have heq (i j : I) : a i * b j = x i / p + y j / q ↔ x i = y j :=
      Real.young_inequality_eq_iff_of_nonneg (ha i) (hb j) (conjExp hp1)
    rw [htrace, hweights, hx, hy, spectral_form_eq_iff]
    constructor
    · intro h i j hw0
      have hgap : ∑ i, ∑ j, w i j * (x i / p + y j / q - a i * b j) = 0 := by
        simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using h.symm
      have hrowgap := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sub_nonneg.mpr (hcompare i j)))).mp
        hgap i (Finset.mem_univ i)
      have hentry := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (hw i j) (sub_nonneg.mpr (hcompare i j)))).mp hrowgap j (Finset.mem_univ j)
      exact (heq i j).mp (sub_eq_zero.mp ((mul_eq_zero.mp hentry).resolve_left hw0)).symm
    · intro h
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hw0 : w i j = 0
      · simp only [hw0, zero_mul]
      · rw [(heq i j).mpr (h i j hw0)]
  · intro hp1 hs
    rw [htrace, hweights]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases (hb j).eq_or_lt with hb0 | hbpos
    · have hb0' : b j = 0 := hb0.symm
      by_cases ha0 : a i = 0
      · simp only [x, y, ha0, hb0', Real.zero_rpow hp.ne', Real.zero_rpow hq, zero_div,
          zero_add, mul_zero, le_refl]
      · have hw0 : w i j = 0 := overlap_zero_of_supported hM.isHermitian hN.isHermitian hs hb0' ha0
        simp only [hw0, zero_mul, le_refl]
    · exact mul_le_mul_of_nonneg_left
        (reverse_scalar_young (ha i) hbpos hp.le hp1.le hq hc hp.ne') (hw i j)
