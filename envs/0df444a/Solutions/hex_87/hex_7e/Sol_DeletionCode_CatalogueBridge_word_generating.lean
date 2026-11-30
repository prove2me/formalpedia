-- Prove2me | solution 1 for DeletionCode.CatalogueBridge.word_generating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:20:58.495372+00:00
-- url     : https://prove2.me/submissions/b7bb5ceb-c9f1-4907-8869-38fd4671c97a

import Definitions.hex_90.hex_6e.Def_DeletionCode_CatalogueWords
import Definitions.hex_06.hex_c1.Def_DeletionCode_SignedRuleCount
import Definitions.hex_c8.hex_17.Def_DeletionCode_CatalogueBridge
import Theorems.hex_20.hex_5e.Thm_DeletionCode_CatalogueBridge_ValidCatalogue_geometry
import Theorems.hex_e1.hex_54.Thm_DeletionCode_CatalogueBridge_ValidCatalogue_rank_disjoint
import Theorems.hex_c8.hex_a3.Thm_DeletionCode_SignedSupport_signed_generating_implies_generating


set_option autoImplicit true
open DeletionCode DeletionCode.CatalogueBridge
open Windows HeaderRecovery CatalogueWords GeneratingModel SignedSupport
open RuleReconstruction SignedRuleCount DescriptionCount
namespace DeletionCode.CatalogueBridge
theorem _root_.solution {k ν R n : ℕ} {x : Letters}
    (bubbles : Fin ν → BubbleWord k) (group : Fin ν → Fin R)
    (hvalid : ValidCatalogue bubbles group)
    (hgen : SignedGenerating (indexedFamily bubbles group).family x n (windowLength k)) :
    (indexedFamily bubbles group).family.Generating x n (windowLength k) :=
  signed_generating_implies_generating (indexedFamily bubbles group).family x n
    (windowLength k) hvalid.geometry hvalid.rank_disjoint hgen
end DeletionCode.CatalogueBridge
