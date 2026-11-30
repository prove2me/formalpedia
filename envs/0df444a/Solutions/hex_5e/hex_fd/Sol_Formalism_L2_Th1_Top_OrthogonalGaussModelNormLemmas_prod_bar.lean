-- Prove2me | solution 1 for Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.prod_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:17:01.322412+00:00
-- url     : https://prove2.me/submissions/b234b457-7445-4023-be26-563821c8901f

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Theorems.hex_71.hex_02.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_mul_bar
import Theorems.hex_85.hex_09.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_normInt_cast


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
theorem _root_.solution {dK : ℕ} (hmod : dK % 4 = 3) (m n : ℤ) :
    ((m : ℂ) + (n : ℂ) * omegaK dK) * ((m : ℂ) + (n : ℂ) * (1 - omegaK dK)) =
      ((normInt dK m n : ℤ) : ℂ) := by
  rw [Formalism.L2.Th1.D.CurveNormEndomorphisms.mul_bar]
  have := congrArg (fun x : ℝ => (x : ℂ)) (Formalism.L2.Th1.D.CurveNormEndomorphisms.normInt_cast hmod m n)
  push_cast at this
  rw [this]
end Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
