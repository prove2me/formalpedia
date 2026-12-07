-- Prove2me | solution 2 for GlobalTheory.PerfectCompletion.pow_root
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:09.772766+00:00
-- url     : https://prove2.me/submissions/c59f304e-7bff-4fe3-852b-d4c9498f271a

import Mathlib
import Definitions.hex_9e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionPrincipalPerfect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PerfectCompletion
variable (l : ℕ) [Fact l.Prime] {V : Type} [CommRing V] [CharP V l] [PerfectRing V l]
theorem solution (c : V) : ((frobeniusEquiv V l).symm c) ^ l = c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
