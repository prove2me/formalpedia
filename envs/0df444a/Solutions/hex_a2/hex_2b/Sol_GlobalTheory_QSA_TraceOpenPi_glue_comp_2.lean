-- Prove2me | solution 2 for GlobalTheory.QSA.TraceOpenPi.glue_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:39.445162+00:00
-- url     : https://prove2.me/submissions/611dcc85-d200-40bd-a01c-4b045a0f0cab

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
theorem solution (x : ℍ[∀ i, R i, a, b]) : glue (fun i => comp i x) = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
