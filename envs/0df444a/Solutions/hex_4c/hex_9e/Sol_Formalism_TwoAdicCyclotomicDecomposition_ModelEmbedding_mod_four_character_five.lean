-- Prove2me | solution 1 for Formalism.TwoAdicCyclotomicDecomposition.ModelEmbedding.mod_four_character_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T11:37:26.566395+00:00
-- url     : https://prove2.me/submissions/71390c44-199d-40af-9029-4ecd76795da0

import Mathlib
import Definitions.hex_3c.hex_86.Def_Formalism_TameInertiaTowers_StatementGroup
import Definitions.hex_11.hex_d1.Def_Formalism_TameInertiaTowers_CentralOrderTwo_MemDecompositionSubgroupIff
import Theorems.hex_3e.hex_67.Thm_Formalism_TwoAdicCyclotomicDecomposition_ModelEmbedding_unitsMap_five_mod_four

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Subgroup
open Formalism Formalism.TwoAdicCyclotomicDecomposition
open ModelEmbedding
open ModelEmbedding
open Formalism.TwoAdicCyclotomicDecomposition.ModelEmbedding
namespace Formalism.TwoAdicCyclotomicDecomposition.ModelEmbedding
theorem _root_.solution (k : ℕ) : chi4 k (u5 (k + 3)) = 1 := by
  rw [chi4, MonoidHom.comp_apply, unitsMap_five_mod_four, map_one]
end Formalism.TwoAdicCyclotomicDecomposition.ModelEmbedding
