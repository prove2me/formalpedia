-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.inParM_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:00.283255+00:00
-- url     : https://prove2.me/submissions/d51f289a-21b2-46d4-a16f-db537370c614

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution {a n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    InParM a M ↔ ∀ i j : ℕ, i < n → j < a → a ≤ i → ent M i j = 0 := by
  constructor
  · intro h i j hi hj ha
    unfold ent
    rw [dif_pos ⟨hi, by omega⟩]
    exact h _ _ hj ha
  · intro h i j hj ha
    have := h i j i.2 hj ha
    unfold ent at this
    rw [dif_pos ⟨i.2, j.2⟩] at this
    exact this
end GlobalTheory.Shin.HcAssoc
