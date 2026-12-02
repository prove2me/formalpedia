-- Prove2me | solution 1 for Formalism.L2.Th1.D.fixedLinear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:12:54.309909+00:00
-- url     : https://prove2.me/submissions/3ef48409-4dd4-4864-b986-32523f868311

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_79.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NonVac
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_e8.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SecondLevelOfNorm
import Theorems.hex_d8.hex_9d.Thm_Formalism_L2_Th1_D_fixed_linear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
theorem solution : FixedLinear := by
  first
  | exact Formalism.L2.Th1.D.fixed_linear
  | (intros; exact Formalism.L2.Th1.D.fixed_linear)
  | (apply Formalism.L2.Th1.D.fixed_linear <;> first | assumption | infer_instance)
