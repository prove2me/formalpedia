-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAbEquiv_symm_tateZeroConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:43:09.340817+00:00
-- url     : https://prove2.me/submissions/c6777db6-8147-4246-a5b0-dade395cd37a

import Mathlib
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
import Definitions.hex_7d.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransferOfCompSubtype
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Theorems.hex_ba.hex_d0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_of
import Theorems.hex_ef.hex_3e.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_galConj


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
theorem _root_.solution (σ : G) {K L : OpenSubgroup G} (hLK : L ≤ K)
    [((L : Subgroup G).subgroupOf K).Normal] (x : tateZero A (K : Subgroup G) (L : Subgroup G)) :
    (D.reciprocityAbEquiv (conjOpen_mono σ hLK) hax).symm (tateZeroConj σ K L x) =
      Abelianization.map (galConj σ K L) ((D.reciprocityAbEquiv hLK hax).symm x) := by
  rw [MulEquiv.symm_apply_eq]
  obtain ⟨z, rfl⟩ := (D.reciprocityAbEquiv hLK hax).surjective x
  rw [MulEquiv.symm_apply_apply]
  induction z using QuotientGroup.induction_on with
  | H q =>
    show tateZeroConj σ K L (D.reciprocityAbEquiv hLK hax (Abelianization.of q)) =
      D.reciprocityAbEquiv (conjOpen_mono σ hLK) hax
        (Abelianization.map (galConj σ K L) (Abelianization.of q))
    rw [Abelianization.map_of, reciprocityAbEquiv_of, reciprocityAbEquiv_of,
      D.reciprocity_galConj hax σ hLK q]
end GroundTheory.LocalField.Abstract.ClassFieldData
