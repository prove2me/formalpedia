-- Prove2me | solution 1 for GlobalTheory.DeRhamSplit.card_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:48:03.568392+00:00
-- url     : https://prove2.me/submissions/52aeacaa-8e53-48e3-b7a9-8f31b4d16930

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DeRhamSplit
open Module TensorProduct
open Formalism.BasicNotions
namespace GlobalTheory.DeRhamSplit
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K LL : Loc.FinExt l)
    (h : ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] Loc.Om l) (x : ↥K.1), τ x ∈ LL.1) :
    Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1 := by
  have := K.2
  rw [← AlgHom.card ℚ_[l] ↥K.1 (Loc.Om l), ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun τ => LL.1.val.comp τ) ⟨?_, ?_⟩
  · intro a b hab
    ext x
    exact DFunLike.congr_fun hab x
  · intro τ
    exact ⟨τ.codRestrict LL.1.toSubalgebra (h τ), by ext x; rfl⟩
end GlobalTheory.DeRhamSplit
