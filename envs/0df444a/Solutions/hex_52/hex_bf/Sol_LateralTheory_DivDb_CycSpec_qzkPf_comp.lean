-- Prove2me | solution 1 for LateralTheory.DivDb.CycSpec_qzkPf.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:45.310295+00:00
-- url     : https://prove2.me/submissions/e1457ccb-1fd6-47ec-b7da-b9ba14eb7ffa

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_6e.hex_50.Def_Development_EtaleCohomology_DivisorCycles_CycSpecQzkPf
import Theorems.hex_0c.hex_71.Thm_LateralTheory_DivDb_CycSpec_qzkPf_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycSpec_qzkPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.CycSpec_qzkPf
theorem _root_.solution {p : Fin n → Mat C N} {y : Mat C N} {π : Equiv.Perm (Fin n)} (hp : Sys p)
    (h : ∀ j, y * p j = p (π j) * y) (r : Fin n) (v : Fin N → C) (hv : p r *ᵥ v = v) (m : ℕ) (q : Fin n) :
    p q *ᵥ (y ^ m *ᵥ v) = if q = (π ^ m) r then y ^ m *ᵥ v else 0 := by
  have hu : y ^ m *ᵥ v = p ((π ^ m) r) *ᵥ (y ^ m *ᵥ v) := by
    conv_lhs => rw [← hv]
    rw [Matrix.mulVec_mulVec, iter h, ← Matrix.mulVec_mulVec]
  rw [hu, Matrix.mulVec_mulVec]
  split_ifs with hq
  · subst hq; rw [(hp.1.idem _).eq]
  · rw [hp.1.ortho hq, Matrix.zero_mulVec]
end LateralTheory.DivDb.CycSpec_qzkPf
