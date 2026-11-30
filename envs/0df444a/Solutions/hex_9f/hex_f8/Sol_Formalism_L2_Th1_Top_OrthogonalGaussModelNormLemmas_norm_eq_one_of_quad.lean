-- Prove2me | solution 1 for Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.norm_eq_one_of_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:41:16.558841+00:00
-- url     : https://prove2.me/submissions/89d01b65-a90c-4f1f-942f-e2579c7a5f94

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Theorems.hex_89.hex_a2.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_le_one_of_quad
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg shortW)
open Formalism.L2.Th1.D (normInt)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
namespace Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] {a b c : K} {t : ℤ}
    (hs : a + b = (t : K)) (hp : a * b = c) (hc : ‖c‖ = 1) : ‖a‖ = 1 := by
  have ha := norm_le_one_of_quad hs hp hc.le
  have hb := norm_le_one_of_quad (a := b) (b := a) (by rw [add_comm]; exact hs)
    (by rw [mul_comm]; exact hp) hc.le
  have h : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, hp, hc]
  refine le_antisymm ha ?_
  calc (1 : ℝ) = ‖a‖ * ‖b‖ := h.symm
    _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg a)
    _ = ‖a‖ := mul_one _
end Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
