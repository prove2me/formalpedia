-- Prove2me | solution 1 for GlobalTheory.T.exists_maxUnramified_embedding_into_Bcris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:52:58.544313+00:00
-- url     : https://prove2.me/submissions/1d74cf3b-d3bd-4edf-971e-32705c798763

import Mathlib
import Definitions.hex_58.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMaxUnramifiedEmbeddingIntoBcris
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_c4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMaxUnramifiedEmbeddingIntoBcrisStatement
import Theorems.hex_1f.hex_c6.Thm_GlobalTheory_MemLoc_exists_unram_to_cris


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ (o : Om l →+* Per.BdRp l) (ι : Per.Bcris l →+* Per.BdR l), IsSec o → Function.Injective ι → (∀ a : Per.Ainf l, ι (Per.aB l a) = algebraMap (Per.BdRp l) (Per.BdR l) (aDp l a)) → IsUnit (l : Per.Bcris l) → ∃ u : ↥(MaximalUnramifiedExtension l) →+* Per.Bcris l, ∀ c : ↥(MaximalUnramifiedExtension l), ι (u c) = algebraMap (Per.BdRp l) (Per.BdR l) (o (c : Om l)) := by
  first | exact @GlobalTheory.MemLoc.exists_unram_to_cris | exact GlobalTheory.MemLoc.exists_unram_to_cris | (intros; apply GlobalTheory.MemLoc.exists_unram_to_cris <;> assumption)
end _root_.GlobalTheory.T
