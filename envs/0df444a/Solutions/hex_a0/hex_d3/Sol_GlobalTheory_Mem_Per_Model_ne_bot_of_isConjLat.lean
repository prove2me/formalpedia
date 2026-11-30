-- Prove2me | solution 1 for GlobalTheory.Mem.Per.Model.ne_bot_of_isConjLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:14:02.703712+00:00
-- url     : https://prove2.me/submissions/dfb83a2e-5cb1-456a-9f9b-223646587ee2

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Per GlobalTheory.Mem.Per.Model
variable {LL : Type} [Field LL] [NumberField LL]
namespace GlobalTheory.Mem.Per.Model
theorem _root_.solution {emb s : LL →+* ℂ} {Λ Λ' : AddSubgroup ℂ} (h : IsConjLat emb s Λ Λ') : Λ' ≠ ⊥ := by
  rintro rfl
  have := h.1
  haveI : IsEmpty {w : ℂ // w ∈ (⊥ : AddSubgroup ℂ) ∧ w ≠ 0} := ⟨fun w => w.2.2 (AddSubgroup.mem_bot.1 w.2.1)⟩
  unfold TaylorLogMetric.discr g2 g3 eisG at *
  rw [tsum_empty, tsum_empty] at *
  norm_num at *
end GlobalTheory.Mem.Per.Model
