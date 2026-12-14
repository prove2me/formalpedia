-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_ObjectsChow_DivCycleGeneric_blkEquiv_apply_b5c60a5abd6f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:33:40.14135+00:00
-- url     : https://prove2.me/submissions/34097ee5-61a2-47e0-a66b-0cb5ab5d93ab

import Mathlib
import Definitions.hex_45.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ImportsAlt
import Definitions.hex_37.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PObjectsDivCycleGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.DivCycleGeneric
open MvPolynomial
variable {n : ℕ}
theorem solution (i : Fin n) : blkEquiv n ⟨(), i⟩ = i := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
