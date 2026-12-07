-- Prove2me | solution 1 for GlobalTheory.WhitHered.revPlace_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:59:00.588589+00:00
-- url     : https://prove2.me/submissions/8a296acd-93eb-4b47-beb9-422d103dc709

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeviProj
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.WhitHered
variable {N c : ℕ} (m : Fin c → ℕ) (hN : ∑ a, m a = N)
namespace GlobalTheory.WhitHered
theorem _root_.solution (b : Fin c) (j : Fin (m (Fin.revPerm b))) :
    revPlace m hN (stdBlocks (fun b => m (Fin.revPerm b)) (sum_rev_eq m hN) ⟨b, j⟩) = stdBlocks m hN ⟨Fin.revPerm b, j⟩ := by
  rw [revPlace, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
  rfl
end GlobalTheory.WhitHered
