-- Prove2me | solution 1 for GlobalTheory.ThK.SplitInv.TrivQuot.rtL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T15:54:32.161681+00:00
-- url     : https://prove2.me/submissions/09724221-c0b2-41a3-9ba5-e2eb4609422f

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]
theorem solution (k : H) (φ : H → ℂ) : rtL k φ = rt k φ := by 
  rfl
