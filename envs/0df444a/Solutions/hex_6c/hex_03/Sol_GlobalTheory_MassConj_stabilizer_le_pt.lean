-- Prove2me | solution 1 for GlobalTheory.MassConj.stabilizer_le_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:16:03.274155+00:00
-- url     : https://prove2.me/submissions/1b468030-3902-4aad-8451-006b436508f8

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
import Theorems.hex_75.hex_0e.Thm_GlobalTheory_MassConj_smul_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MassConj.smul_pt

set_option autoImplicit false
open GlobalTheory GlobalTheory.MassConj
variable {H X : Type} [Group H] [MulAction H X]
namespace GlobalTheory.MassConj
theorem _root_.solution (p : ConjPair H X) :
    MulAction.stabilizer H p ≤ MulAction.stabilizer H p.pt := by
  intro δ hδ
  rw [MulAction.mem_stabilizer_iff] at hδ ⊢
  rw [← smul_pt, hδ]
end GlobalTheory.MassConj
