-- Prove2me | solution 3 for GlobalTheory.QSA.TraceOpenPi.nrm_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:28.029392+00:00
-- url     : https://prove2.me/submissions/b325f970-4527-403b-858c-c0e745f9878d

import Mathlib
import Definitions.hex_0d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOpen
import Definitions.hex_9e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Quaternion Topology
open GlobalTheory GlobalTheory.QSA
open GlobalTheory.QSA.TraceOpenPi
variable {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)] {a b : ∀ i, R i}
theorem solution (i : ι) (x : ℍ[∀ i, R i, a, b]) : nrm (comp i x) = nrm x i := by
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
  | (try unfold nrm; try unfold comp; first | rfl | ring | abel | norm_num | simp_all | grind)
