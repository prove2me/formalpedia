-- Prove2me | solution 3 for GlobalTheory.PerfectCompletion.pow_root
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:03.34387+00:00
-- url     : https://prove2.me/submissions/0f5fc4b4-182e-4ae7-a05b-e03446221210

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold frobeniusEquiv; try unfold symm; first | rfl | ring | abel | norm_num | simp_all | grind)
