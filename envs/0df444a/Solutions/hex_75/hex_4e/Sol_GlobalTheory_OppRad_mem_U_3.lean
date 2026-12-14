-- Prove2me | solution 3 for GlobalTheory.OppRad.mem_U
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:27.518462+00:00
-- url     : https://prove2.me/submissions/a1e9062e-17a5-47fc-b93a-036652b2afda

import Mathlib
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
