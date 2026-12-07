-- Prove2me | solution 2 for GlobalTheory.OppRad.mem_U
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:44.956269+00:00
-- url     : https://prove2.me/submissions/c0abac4c-1896-4f85-a0cd-039d220c9d6c

import Mathlib
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OppRad
open scoped Classical
variable {R : Type} [Ring R]
theorem solution {p q : R} {u : Rˣ} : u ∈ U p q ↔ p * (u.val - 1) = u.val - 1 ∧ (u.val - 1) * q = u.val - 1 := by 
  exact Iff.rfl
