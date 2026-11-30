-- Prove2me | solution 1 for GlobalTheory.T.towerLevelEmbedding_injective_range_adjoinRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:03.060807+00:00
-- url     : https://prove2.me/submissions/35dc5205-b6c4-44c9-adf4-2a55ba58633b

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRoots
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Theorems.hex_e5.hex_df.Thm_GlobalTheory_K5_LevEmb_emb_inj_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (m : ℕ), 1 ≤ m → ∀ ι : On p m →ₐ[O0 p] Ω, IsEmb T m ι →
  Function.Injective ι ∧ ι.range = Lev T m := by
  first | exact @GlobalTheory.K5.LevEmb.emb_inj_range | exact GlobalTheory.K5.LevEmb.emb_inj_range | (intros; apply GlobalTheory.K5.LevEmb.emb_inj_range <;> assumption)
end _root_.GlobalTheory.T
