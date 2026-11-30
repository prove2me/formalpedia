-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.ClassFieldData.reciprocityAbEquiv_symm_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:42:31.825136+00:00
-- url     : https://prove2.me/submissions/cb8ba57d-eb50-4060-85c5-82b55b23fefc

import Mathlib
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
import Definitions.hex_7d.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransferOfCompSubtype
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Theorems.hex_ba.hex_d0.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_of
import Theorems.hex_92.hex_bb.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_frobenius_of_unramified
import Theorems.hex_40.hex_89.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_tateZeroVal_mk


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
variable {K L : OpenSubgroup G} (hLK : L ≤ K) [((L : Subgroup G).subgroupOf K).Normal]
  (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
namespace GroundTheory.LocalField.Abstract.ClassFieldData
theorem _root_.solution (hu : (K : Subgroup G) ⊓ D.deg.ker ≤ L)
    {φ : (K : Subgroup G)} (hφ : D.relDeg K φ = Multiplicative.ofAdd 1)
    (a : fixedModule A (K : Subgroup G)) :
    (D.reciprocityAbEquiv hLK hax).symm (a : tateZero A (K : Subgroup G) (L : Subgroup G)) =
      Abelianization.of (φ : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) ^
        (proj (D.relInertiaDegreePNat hLK) (Multiplicative.toAdd (D.valuation K a))).val := by
  obtain ⟨π, hπ⟩ := D.exists_prime K
  rw [MulEquiv.symm_apply_eq, map_pow, reciprocityAbEquiv_of,
    reciprocity_frobenius_of_unramified hLK hax hu hφ hπ]
  apply (D.tateZeroVal_bijective hax hLK hu).1
  rw [map_pow, tateZeroVal_mk, tateZeroVal_mk, valuationMod_apply, valuationMod_apply, hπ, toAdd_ofAdd,
    map_one, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
end GroundTheory.LocalField.Abstract.ClassFieldData
