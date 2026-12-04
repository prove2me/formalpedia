-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.int_dZ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:15:23.547154+00:00
-- url     : https://prove2.me/submissions/f0d2366e-ae76-41dc-a065-6b6447b74e75

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (f G : ℂ → ℂ)
    (hf : ∀ x ∈ tsupport G, DifferentiableAt ℝ f x) (hG : ∀ x ∈ tsupport f, DifferentiableAt ℝ G x)
    (h1 : Integrable (fun x => fderiv ℝ f x 1 * G x)) (h2 : Integrable (fun x => f x * fderiv ℝ G x 1))
    (h3 : Integrable (fun x => fderiv ℝ f x Complex.I * G x))
    (h4 : Integrable (fun x => f x * fderiv ℝ G x Complex.I)) (h5 : Integrable (fun x => f x * G x)) :
    ∫ x, NF.dZ f x * G x = -∫ x, f x * NF.dZ G x := by
  have e1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := (1 : ℂ)) h1 h2 h5 hf hG
  have e2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := Complex.I) h3 h4 h5 hf hG
  have l1 : ∫ x, NF.dZ f x * G x =
      (1 / 2 : ℂ) * ((∫ x, fderiv ℝ f x 1 * G x) - Complex.I * ∫ x, fderiv ℝ f x Complex.I * G x) := by
    rw [← integral_const_mul, ← integral_sub h1 (h3.const_mul _), ← integral_const_mul]
    congr 1; funext x; unfold NF.dZ; ring
  have l2 : ∫ x, f x * NF.dZ G x =
      (1 / 2 : ℂ) * ((∫ x, f x * fderiv ℝ G x 1) - Complex.I * ∫ x, f x * fderiv ℝ G x Complex.I) := by
    rw [← integral_const_mul, ← integral_sub h2 (h4.const_mul _), ← integral_const_mul]
    congr 1; funext x; unfold NF.dZ; ring
  rw [l1, l2, e1, e2]
  ring
end Formalism.FourierDecayAlt.P5.HerB
