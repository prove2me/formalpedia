-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAbEquiv_symm_tateZeroIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:45.980876+00:00
-- url     : https://prove2.me/submissions/0cb01a56-c6c8-444f-a9b5-0a470cb33b14

import Mathlib
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
import Definitions.hex_7d.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransferOfCompSubtype
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Theorems.hex_3b.hex_10.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_apply
import Theorems.hex_ba.hex_d0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_of
import Theorems.hex_28.hex_e4.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_verlagerung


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
theorem _root_.solution {K K' L : OpenSubgroup G}
    [((L : Subgroup G).subgroupOf K).Normal] [((L : Subgroup G).subgroupOf K').Normal]
    (hLK' : L ≤ K') (hK'K : K' ≤ K) (x : tateZero A (K : Subgroup G) (L : Subgroup G)) :
    (D.reciprocityAbEquiv hLK' hax).symm (tateZeroIncl hLK' hK'K x) =
      Abelianization.lift (verlagerung hK'K) ((D.reciprocityAbEquiv (hLK'.trans hK'K) hax).symm x) := by
  rw [MulEquiv.symm_apply_eq]
  obtain ⟨z, rfl⟩ := (D.reciprocityAbEquiv (hLK'.trans hK'K) hax).surjective x
  rw [MulEquiv.symm_apply_apply]
  induction z using QuotientGroup.induction_on with
  | H q =>
    show tateZeroIncl hLK' hK'K (D.reciprocityAbEquiv (hLK'.trans hK'K) hax (Abelianization.of q)) =
      D.reciprocityAbEquiv hLK' hax (Abelianization.lift (verlagerung hK'K) (Abelianization.of q))
    rw [Abelianization.lift_apply_of, reciprocityAbEquiv_of, reciprocityAbEquiv_apply, reciprocityAb,
      D.reciprocity_verlagerung hax hLK' hK'K q]
end GroundTheory.LocalField.Abstract.ClassFieldData
