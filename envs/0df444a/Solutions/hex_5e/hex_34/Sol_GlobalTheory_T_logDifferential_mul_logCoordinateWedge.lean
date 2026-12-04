-- Prove2me | solution 1 for GlobalTheory.T.logDifferential_mul_logCoordinateWedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:00:16.933237+00:00
-- url     : https://prove2.me/submissions/e17252c2-31ca-4c95-8645-de72034469d8

import Mathlib
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDifferentialMulLogCoordinateWedge
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_30.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDifferentialMulLogCoordinateWedgeStatement
import Theorems.hex_3f.hex_c7.Thm_GlobalTheory_LogDR_dlog_mul_logWedge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (n : ℕ) (x : Fin n → Kˣ) (i : Fin n) (I : Finset (Fin n)), (i ∈ I → ExteriorAlgebra.ι K (dlog (x i)) * logWedge x I = 0) ∧ (i ∉ I → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ExteriorAlgebra.ι K (dlog (x i)) * logWedge x I = ε • logWedge x (insert i I)) := by
  first | exact @GlobalTheory.LogDR.dlog_mul_logWedge | exact GlobalTheory.LogDR.dlog_mul_logWedge | (intros; apply GlobalTheory.LogDR.dlog_mul_logWedge <;> assumption)
end _root_.GlobalTheory.T
