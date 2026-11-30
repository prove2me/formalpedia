-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAb_map_galRestrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:14.256783+00:00
-- url     : https://prove2.me/submissions/7d397123-d5f4-4b25-8121-863c875b54f4

import Mathlib
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
import Definitions.hex_7d.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransferOfCompSubtype
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Theorems.hex_99.hex_0a.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAb_of
import Theorems.hex_42.hex_cf.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_galRestrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open ProfiniteInteger MulAction
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  {D : ClassFieldData G A}
variable (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution {K L K' L' : OpenSubgroup G} (hLK : L ≤ K)
    [((L : Subgroup G).subgroupOf K).Normal] (hL'K' : L' ≤ K')
    [((L' : Subgroup G).subgroupOf K').Normal] (hK : K' ≤ K) (hL : L' ≤ L)
    (z : Abelianization ((K' : Subgroup G) ⧸ (L' : Subgroup G).subgroupOf K')) :
    D.reciprocityAb hLK hax (Abelianization.map (galRestrict hK hL) z) =
      normTateZero hK hL hL'K' hLK (D.reciprocityAb hL'K' hax z) := by
  induction z using QuotientGroup.induction_on with
  | H q =>
    show D.reciprocityAb hLK hax (Abelianization.map (galRestrict hK hL) (Abelianization.of q)) =
      normTateZero hK hL hL'K' hLK (D.reciprocityAb hL'K' hax (Abelianization.of q))
    rw [Abelianization.map_of, reciprocityAb_of, reciprocityAb_of,
      D.reciprocity_galRestrict hax hLK hL'K' hK hL q]
end GroundTheory.LocalField.Abstract.ClassFieldData
