-- Prove2me | solution 1 for GlobalTheory.T.unitary_congruence_prescribed_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:33:59.039233+00:00
-- url     : https://prove2.me/submissions/52bf9f8c-1b21-49a0-a0f0-6a106c810a6d

import Mathlib
import Definitions.hex_8e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDet
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Theorems.hex_fd.hex_1d.Thm_GlobalTheory_detfix_unitary_transvection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (τ : R →+* R) (H : Matrix n n R) (e : n → R) (p u s : R) (k : ℕ), (∀ a, τ (τ a) = a) → Formalism.UG.cT τ H = H → IsUnit (Formalism.UG.hform τ H e e) → u * τ u = 1 → u = 1 + p ^ (k + 1) * s → ∃ g M : Matrix n n R, Formalism.UG.cT τ g * H * g = H ∧ g.det = u ∧ g = 1 + p ^ (k + 1) • M := by
  first | exact @GlobalTheory.detfix_unitary_transvection | exact GlobalTheory.detfix_unitary_transvection | (intros; apply GlobalTheory.detfix_unitary_transvection <;> assumption)
end _root_.GlobalTheory.T
