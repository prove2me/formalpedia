-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_C_cHess_two_mul_398f74d7a0ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:43.120285+00:00
-- url     : https://prove2.me/submissions/50ea8d88-f73b-4ee2-a724-0600e0765415

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Heights₂.Heights Metric Set Filter Topology Matrix
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.ChartRestriction.G.Geo (cxHessian maDensity)
open scoped ENNReal ComplexOrder
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
namespace ChowFormHeightComparison₂.CF.C
theorem _root_.solution {D : ℕ} {ψ : (Fin D → ℂ) → ℝ} {v : V D} (hψ : ContDiffAt ℝ 2 ψ v.ofLp) :
    cHess D (fun w => ((2 * ψ w.ofLp : ℝ) : ℂ)) v = (2 : ℂ) • cxHessian ψ v.ofLp := by
  let L : V D →L[ℝ] (Fin D → ℂ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D => ℂ) : V D →L[ℝ] (Fin D → ℂ))
  have hL (w : V D) : L w = w.ofLp := rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) v.ofLp :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ w in 𝓝 v, DifferentiableAt ℝ ψ (L w) :=
    L.continuous.continuousAt.eventually
      ((hψ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num))
  have h1 : ∀ᶠ w in 𝓝 v, ∀ b, fderiv ℝ (fun w : V D => ((2 * ψ w.ofLp : ℝ) : ℂ)) w b =
      2 * ((fderiv ℝ ψ (L w) (L b) : ℝ) : ℂ) := by
    filter_upwards [hev] with w hw b
    have := Complex.ofRealCLM.hasFDerivAt.comp w ((hw.hasFDerivAt.comp w L.hasFDerivAt).const_mul 2)
    have e : HasFDerivAt (fun w : V D => ((2 * ψ w.ofLp : ℝ) : ℂ)) _ w := this
    rw [e.fderiv]
    simp
  have h2 (c : Fin D → ℂ) : HasFDerivAt (fun w : V D => ((fderiv ℝ ψ (L w) c : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (((fderiv ℝ (fderiv ℝ ψ) v.ofLp).flip c).comp L)) v := by
    have a1 : HasFDerivAt (fun x => fderiv ℝ ψ x c) ((fderiv ℝ (fderiv ℝ ψ) v.ofLp).flip c) (L v) := by
      have := (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp _ hd.hasFDerivAt
      exact this
    exact Complex.ofRealCLM.hasFDerivAt.comp v (a1.comp v L.hasFDerivAt)
  ext j k
  have h3 : wdb D k (fun w : V D => ((2 * ψ w.ofLp : ℝ) : ℂ)) =ᶠ[𝓝 v] fun w =>
      ((fderiv ℝ ψ (L w) (L (bas D k)) : ℝ) : ℂ) + Complex.I * ((fderiv ℝ ψ (L w) (L (Complex.I • bas D k)) : ℝ) : ℂ) := by
    filter_upwards [h1] with w hw
    rw [wdb, hw, hw]
    ring
  have h4 := (h2 (L (bas D k))).add ((h2 (L (Complex.I • bas D k))).const_mul Complex.I)
  have h5 : HasFDerivAt (wdb D k (fun w : V D => ((2 * ψ w.ofLp : ℝ) : ℂ))) _ v := h4.congr_of_eventuallyEq h3
  have hb (i : Fin D) : L (bas D i) = Pi.single i 1 := by
    rw [hL]; simp [bas]
  have hb' (i : Fin D) : L (Complex.I • bas D i) = Complex.I • Pi.single i 1 := by
    rw [hL, WithLp.ofLp_smul, ← hL, hb]
  rw [cHess, Matrix.of_apply, wd, h5.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Complex.ofRealCLM_apply, hb, hb', smul_eq_mul, Matrix.smul_apply, cxHessian]
  push_cast
  linear_combination (-(((fderiv ℝ (fderiv ℝ ψ) v.ofLp) (Complex.I • Pi.single j 1)
    (Complex.I • Pi.single k 1) : ℝ) : ℂ) / 2) * Complex.I_mul_I
end ChowFormHeightComparison₂.CF.C
