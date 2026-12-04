-- Prove2me | solution 1 for GlobalTheory.T.exists_level_characters_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:48:31.277565+00:00
-- url     : https://prove2.me/submissions/b95777ef-c27c-4b5e-b3d2-db73a274c84a

import Mathlib
import Definitions.hex_af.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelCharactersLarge
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelCharactersLargeStatement
import Theorems.hex_02.hex_33.Thm_GlobalTheory_Mem_LevelPrime_exists_levCh_gt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P : PreCh) (N : ℕ), ∃ L : LevCh P, ∀ u, N < L.T u := by
  first | exact @GlobalTheory.Mem.LevelPrime.exists_levCh_gt | exact GlobalTheory.Mem.LevelPrime.exists_levCh_gt | (intros; apply GlobalTheory.Mem.LevelPrime.exists_levCh_gt <;> assumption)
end _root_.GlobalTheory.T
