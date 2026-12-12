-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P45.positivePartTraceInequality
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:33:53.65475+00:00
-- url     : https://prove2.me/submissions/89277228-fb81-48e3-8f99-6e0b3543698c

import Definitions.hex_85.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P45

noncomputable section

open Matrix Set MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace PositivePartTrace

open QAlgorithms.Papers.Independent.Information100.P07
  (operatorRange positivePart positiveProjection)
open QAlgorithms.Papers.Independent.Claimed50.P15 (positiveMatrixRpow)

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "M" => Matrix I I ℂ

private theorem trace_mul_nonneg {X Y : M} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨Z, hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hZ, star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm Zᴴ (Z * Y)]
  exact (Complex.nonneg_iff.mp (hY.mul_mul_conjTranspose_same Z).trace_nonneg).1

private theorem trace_mul_mono_right (X : M) (hX : X.PosSemidef) {Y Z : M} (h : Y ≤ Z) :
    (X * Y).trace.re ≤ (X * Z).trace.re := by
  have hp := trace_mul_nonneg hX (Matrix.le_iff.mp h)
  rwa [mul_sub, trace_sub, Complex.sub_re, sub_nonneg] at hp

private theorem trace_mul_le_trace {P Y : M} (hP : (1 - P).PosSemidef) (hY : Y.PosSemidef) :
    (P * Y).trace.re ≤ Y.trace.re := by
  have hp := trace_mul_nonneg hP hY
  rwa [sub_mul, one_mul, trace_sub, Complex.sub_re, sub_nonneg] at hp

private theorem positivePart_eq (D : M) : positivePart D = D⁺ := by
  rw [positivePart, CFC.posPart_def, cfcₙ_eq_cfc]
  rfl

private theorem euclidean_mul (X Y : M) (v : EuclideanSpace ℂ I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem projection_properties (D : M) (hD : D.IsHermitian) :
    (positiveProjection D).PosSemidef ∧ (1 - positiveProjection D).PosSemidef ∧
      positiveProjection D * D = D⁺ := by
  let S := operatorRange (positivePart D)
  let P := positiveProjection D
  have hp_apply (v : EuclideanSpace ℂ I) : P.toEuclideanLin v = S.starProjection v := by
    change toEuclideanLin (toEuclideanLin.symm _) v = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hPh : P.IsHermitian := by
    apply isSymmetric_toEuclideanLin_iff.mp
    intro x y
    simpa only [hp_apply] using S.inner_starProjection_left_eq_right x y
  have hPP : P * P = P := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    rw [euclidean_mul, hp_apply, hp_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)
  have hp : P.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self P
    rwa [hPh.eq, hPP] at this
  have hcomp : (1 - P).PosSemidef := by
    have hQ : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hPh
    have := posSemidef_conjTranspose_mul_self (1 - P)
    simpa only [hQ.eq, sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero] using this
  have hpos : P * D⁺ = D⁺ := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    rw [euclidean_mul, hp_apply, Submodule.starProjection_eq_self_iff]
    exact ⟨v, by rw [← positivePart_eq]⟩
  have hneg : D⁻ * P = 0 := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    rw [euclidean_mul]
    obtain ⟨w, hw⟩ := S.starProjection_apply_mem v
    rw [hp_apply, ← hw, positivePart_eq, ← euclidean_mul, CFC.negPart_mul_posPart]
    simp
  have hneg' : P * D⁻ = 0 := by
    have hNh := (CFC.negPart_nonneg D).posSemidef.isHermitian
    simpa only [conjTranspose_mul, hPh.eq, hNh.eq, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hneg
  have hsplit := CFC.posPart_sub_negPart D hD
  refine ⟨hp, hcomp, ?_⟩
  calc
    P * D = P * (D⁺ - D⁻) := by rw [hsplit]
    _ = D⁺ := by rw [mul_sub, hpos, hneg', sub_zero]

private def traceLeft (C : M) : M →L[ℝ] ℝ :=
  Complex.reCLM.comp (((traceLinearMap I ℝ ℂ).comp (LinearMap.mulLeft ℝ C)).toContinuousLinearMap)

private theorem traceLeft_apply (C X : M) : traceLeft C X = (C * X).trace.re := rfl

/-- Positivity of the trace of the derivative along the segment from `B` to `A`. -/
private theorem resolvent_derivative_nonneg (B D P V : M) (u x : ℝ)
    (hB : B.PosSemidef) (hD : D.IsHermitian) (hV : V.IsHermitian) (hx : 0 ≤ x)
    (hP : P.PosSemidef) (hPc : (1 - P).PosSemidef) (hPD : P * D = D⁺)
    (hCV : (B + u • D + x • (1 : M)) * V = 1)
    (hVC : V * (B + u • D + x • (1 : M)) = 1) :
    0 ≤ (P * B * (V * D * V)).trace.re := by
  let W := V * D * V
  have hQ : (D⁺).PosSemidef := (CFC.posPart_nonneg D).posSemidef
  have hW : W ≤ V * D⁺ * V := by
    apply Matrix.le_iff.mpr
    rw [show V * D⁺ * V - W = V * (D⁺ - D) * V by dsimp [W]; noncomm_ring]
    simpa only [hV.eq] using (Matrix.le_iff.mp (CFC.le_posPart hD)).mul_mul_conjTranspose_same V
  have hVQV : (V * D⁺ * V).PosSemidef := by
    simpa only [hV.eq] using hQ.mul_mul_conjTranspose_same V
  have hVKV : (V * B * V).PosSemidef := by
    simpa only [hV.eq] using hB.mul_mul_conjTranspose_same V
  have hbound : (P * W).trace.re ≤ (D⁺ * (V * V)).trace.re := by
    calc
      _ ≤ (P * (V * D⁺ * V)).trace.re := trace_mul_mono_right P hP hW
      _ ≤ (V * D⁺ * V).trace.re := trace_mul_le_trace hPc hVQV
      _ = _ := by rw [trace_mul_comm (V * D⁺) V, ← Matrix.mul_assoc V V D⁺, trace_mul_comm (V * V) D⁺]
  have hCW : (B + u • D + x • (1 : M)) * W = D * V := by
    simp only [W, ← Matrix.mul_assoc, hCV, one_mul]
  have hBW : B * W = D * V - u • (D * W) - x • W := by
    simp only [add_mul, smul_mul_assoc, one_mul] at hCW
    rw [← hCW]
    abel
  have hWV : V * B * V + u • W + x • (V * V) = V := by
    have h := congrArg (fun X : M => X * V) hVC
    simpa only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, W] using h
  have hreplace : V - u • W = V * B * V + x • (V * V) := by
    calc
      _ = (V * B * V + u • W + x • (V * V)) - u • W := by rw [hWV]
      _ = _ := by abel
  have htrace : P * B * W = D⁺ * (V * B * V) + x • (D⁺ * (V * V)) - x • (P * W) := by
    calc
      _ = D⁺ * (V - u • W) - x • (P * W) := by
        rw [Matrix.mul_assoc P B W, hBW]
        simp only [mul_sub, mul_smul_comm, ← Matrix.mul_assoc, hPD]
      _ = _ := by rw [hreplace, mul_add, mul_smul_comm]
  change 0 ≤ (P * B * W).trace.re
  rw [htrace, trace_sub, trace_add, Complex.sub_re, Complex.add_re, trace_smul, trace_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have hnonneg := trace_mul_nonneg hQ hVKV
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hbound)]

omit [Fintype I] in
private theorem shifted_posDef {B : M} (hB : B.PosSemidef) {x : ℝ} (hx : 0 < x) :
    (B + x • (1 : M)).PosDef :=
  Matrix.PosDef.posSemidef_add hB (Matrix.PosDef.one.smul hx)

private theorem resolvent_trace_nonneg (A B P : M) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hP : P.PosSemidef) (hPc : (1-P).PosSemidef) (hPD : P * (A-B) = (A-B)⁺)
    (x : ℝ) (hx : 0 < x) :
    0 ≤ (P * B * ((B + x • (1 : M))⁻¹ - (A + x • (1 : M))⁻¹)).trace.re := by
  let D := A - B
  let C (u : ℝ) : M := B + u • D + x • (1 : M)
  let F (u : ℝ) : ℝ := -traceLeft (P * B) ((C u)⁻¹)
  have hD : D.IsHermitian := hA.isHermitian.sub hB.isHermitian
  have hC (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (C u).PosDef := by
    apply shifted_posDef _ hx
    have hconv : ((1 - u) • B + u • A).PosSemidef :=
      (hB.smul (sub_nonneg.mpr hu.2)).add (hA.smul hu.1)
    convert hconv using 1
    dsimp [D]
    module
  have hderiv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (traceLeft (P * B) ((C u)⁻¹ * D * (C u)⁻¹)) u := by
    have hc' : HasDerivAt C D u := by
      have := ((hasDerivAt_id u).smul_const D).const_add B |>.add_const (x • (1 : M))
      simpa only [id, one_smul] using this
    obtain ⟨U, hU⟩ := (hC u hu).isUnit
    have hInvU : (↑U⁻¹ : M) = (C u)⁻¹ := by
      rw [← hU, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) U)
    rw [hU, hInvU] at hi
    have hh := (-(traceLeft (P * B))).hasFDerivAt.comp_hasDerivAt u (hi.comp_hasDerivAt u hc')
    change HasDerivAt (fun v => -traceLeft (P * B) (Ring.inverse (C v)))
      (-traceLeft (P * B) (-((C u)⁻¹ * D * (C u)⁻¹))) u at hh
    simpa only [F, Matrix.nonsing_inv_eq_ringInverse, map_neg, neg_neg] using hh
  have hmono : MonotoneOn F (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hderiv u hu').deriv, traceLeft_apply]
      have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hC u hu').isUnit
      exact resolvent_derivative_nonneg B D P (C u)⁻¹ u x hB hD
        (hC u hu').posSemidef.inv.isHermitian hx.le hP hPc hPD
        (Matrix.mul_nonsing_inv _ hd) (Matrix.nonsing_inv_mul _ hd)
  have h0 : C 0 = B + x • (1 : M) := by simp [C]
  have h1 : C 1 = A + x • (1 : M) := by simp [C, D, add_sub_cancel]
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [F] at h
  rw [h0, h1, neg_le_neg_iff] at h
  rwa [← traceLeft_apply, map_sub, sub_nonneg]

private theorem pow_zero {A : M} (hA : A.PosSemidef) : positiveMatrixRpow A 0 = 1 := by
  unfold positiveMatrixRpow
  simp only [Real.rpow_zero]
  exact cfc_const_one (p := IsSelfAdjoint) ℝ A hA.isHermitian

private theorem pow_one {A : M} (hA : A.PosSemidef) : positiveMatrixRpow A 1 = A := by
  unfold positiveMatrixRpow
  simp only [Real.rpow_one]
  exact cfc_id' (p := IsSelfAdjoint) ℝ A hA.isHermitian

private theorem integral_kernel (B : M) (hB : B.PosSemidef) {p x : ℝ}
    (hp : p < 1) (hx : 0 < x) :
    cfcₙ (Real.rpowIntegrand₀₁ p x) B =
      algebraMap ℝ M (x ^ (p - 1)) - x ^ p • (B + x • (1 : M))⁻¹ := by
  have hcq : ContinuousOn (fun z : ℝ => (x + z)⁻¹) (quasispectrum ℝ B) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun z hz =>
      (add_pos_of_pos_of_nonneg hx (quasispectrum_nonneg_of_nonneg B hB.nonneg z hz)).ne'
  rw [cfcₙ_eq_cfc (hf := by
        rw [Real.rpowIntegrand₀₁_eq_sub hp.ne hx]
        exact continuousOn_const.sub (continuousOn_const.mul hcq))
      (hf0 := Real.rpowIntegrand₀₁_zero_right), Real.rpowIntegrand₀₁_eq_sub hp.ne hx]
  have hn (z : ℝ) (hz : z ∈ spectrum ℝ B) : x + z ≠ 0 :=
    (add_pos_of_pos_of_nonneg hx (spectrum_nonneg_of_nonneg hB.nonneg hz)).ne'
  have hc : ContinuousOn (fun z : ℝ => (x + z)⁻¹) (spectrum ℝ B) := by
    exact (continuousOn_const.add continuousOn_id).inv₀ hn
  rw [cfc_sub (fun _ : ℝ => x ^ (p - 1)) (fun z : ℝ => x ^ p * (x + z)⁻¹) B
      (hf := continuousOn_const) (hg := continuousOn_const.mul hc),
    cfc_const (p := IsSelfAdjoint) (x ^ (p - 1)) B hB.isHermitian,
    cfc_const_mul (p := IsSelfAdjoint) (x ^ p) (fun z : ℝ => (x + z)⁻¹) B hc,
    cfc_inv (p := IsSelfAdjoint) (fun z : ℝ => x + z) B hn (by fun_prop) hB.isHermitian,
    cfc_const_add (p := IsSelfAdjoint) x (fun z : ℝ => z) B continuousOn_id hB.isHermitian,
    cfc_id' (p := IsSelfAdjoint) ℝ B hB.isHermitian,
    ← Matrix.nonsing_inv_eq_ringInverse]
  simp only [Algebra.algebraMap_eq_smul_one, add_comm (x • (1 : M)) B]

/-- The weighted trace inequality in Lemma 2 of Audenaert et al. -/
private theorem power_trace_nonneg (A B P : M) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hP : P.PosSemidef) (hPc : (1-P).PosSemidef) (hPD : P * (A - B) = (A - B)⁺)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ (P * B * (positiveMatrixRpow A p - positiveMatrixRpow B p)).trace.re := by
  rcases hp1.lt_or_eq with hp1 | rfl
  · let q : ℝ≥0 := ⟨p, hp.le⟩
    have hq : q ∈ Ioo (0 : ℝ≥0) 1 := ⟨hp, hp1⟩
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ M hq
    obtain ⟨hAi, hAe⟩ := hμ A hA.nonneg
    obtain ⟨hBi, hBe⟩ := hμ B hB.nonneg
    have hpA : positiveMatrixRpow A p = A ^ q := by
      rw [CFC.nnrpow_eq_rpow hq.1, CFC.rpow_eq_cfc_real hA.nonneg]
      rfl
    have hpB : positiveMatrixRpow B p = B ^ q := by
      rw [CFC.nnrpow_eq_rpow hq.1, CFC.rpow_eq_cfc_real hB.nonneg]
      rfl
    rw [hpA, hpB, hAe, hBe, ← traceLeft_apply, ← integral_sub hAi hBi]
    have hint : Integrable (fun x => cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) x) A -
        cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) x) B) (μ.restrict (Ioi 0)) := hAi.sub hBi
    rw [← (traceLeft (P * B)).integral_comp_comm hint]
    refine setIntegral_nonneg measurableSet_Ioi ?_
    intro x hx
    change 0 ≤ traceLeft (P * B) (cfcₙ (Real.rpowIntegrand₀₁ p x) A -
      cfcₙ (Real.rpowIntegrand₀₁ p x) B)
    rw [integral_kernel A hA hp1 hx, integral_kernel B hB hp1 hx,
      show ∀ c d e : M, (c - d) - (c - e) = e - d by intros; abel,
      ← smul_sub, map_smul, smul_eq_mul, traceLeft_apply]
    exact mul_nonneg (Real.rpow_nonneg hx.le _) (resolvent_trace_nonneg A B P hA hB hP hPc hPD x hx)
  · have hDP : (A - B) * P = (A - B)⁺ := by
      simpa only [conjTranspose_mul, hP.isHermitian.eq,
        (hA.isHermitian.sub hB.isHermitian).eq, (CFC.posPart_nonneg (A - B)).posSemidef.isHermitian.eq]
        using congrArg Matrix.conjTranspose hPD
    rw [pow_one hA, pow_one hB, trace_mul_cycle, hDP]
    exact trace_mul_nonneg ((CFC.posPart_nonneg (A - B)).posSemidef) hB

private theorem main (A B : M) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (positiveProjection (A - B) * B *
      (positiveMatrixRpow A t - positiveMatrixRpow B t)).trace.re := by
  rcases ht0.eq_or_lt with rfl | ht
  · rw [pow_zero hA, pow_zero hB, sub_self, mul_zero, trace_zero, Complex.zero_re]
  · obtain ⟨hP, hPc, hPD⟩ := projection_properties (A - B) (hA.isHermitian.sub hB.isHermitian)
    exact power_trace_nonneg A B _ hA hB hP hPc hPD t ht ht1

end PositivePartTrace

open QAlgorithms.Papers.Independent.Information100.P07 (positiveProjection)
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Claimed50.P15 (positiveMatrixRpow)

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (A B : Mat I) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (positiveProjection (A - B) * B *
      (positiveMatrixRpow A t - positiveMatrixRpow B t)).trace.re :=
  PositivePartTrace.main A B hA hB t ht0 ht1
