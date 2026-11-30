-- Prove2me | solution 1 for Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.sum_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:38:20.581685+00:00
-- url     : https://prove2.me/submissions/4678366e-5a29-4ae9-8f70-d4c2c3bb56eb

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast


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
variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])
namespace Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
theorem _root_.solution (dK : ℕ) (m : ℤ) :
    ι ((m : ℂ) + ((1 : ℤ) : ℂ) * omegaK dK) + ι ((m : ℂ) + ((1 : ℤ) : ℂ) * (1 - omegaK dK)) =
      ((2 * m + 1 : ℤ) : ℂ_[p]) := by
  rw [← map_add]
  have e : ((m : ℂ) + ((1 : ℤ) : ℂ) * omegaK dK) + ((m : ℂ) + ((1 : ℤ) : ℂ) * (1 - omegaK dK)) =
      ((2 * m + 1 : ℤ) : ℂ) := by
    push_cast
    ring
  rw [e, map_intCast]
end Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
