-- Prove2me | solution 1 for GlobalTheory.RigidSections.exists_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:55:12.375524+00:00
-- url     : https://prove2.me/submissions/1e4b3556-5b9b-4ab9-84c4-f162785cf6b1

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtIffStalks
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Theorems.hex_9b.hex_b3.Thm_GlobalTheory_RigidSections_exists_secPush
import Theorems.hex_6c.hex_b6.Thm_GlobalTheory_RigidSections_prF_fst
import Theorems.hex_05.hex_8e.Thm_GlobalTheory_RigidSections_prF_snd
import Theorems.hex_87.hex_8e.Thm_GlobalTheory_RigidSections_tf_over
import Theorems.hex_83.hex_a6.Thm_GlobalTheory_RigidSections_push_fe
import Theorems.hex_e3.hex_76.Thm_P2M_GlobalTheory_FamFieldPull_fam__pr_1c2fe15d99d2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidSections
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} (hD : IsPullDeg (RingHom.id R) D D')
variable (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.RigidSections
theorem _root_.solution (hG : GlobalFnsSt) (k : ℕ) (s' : Fam D' F k) : ∃ s : Fam D F k, FamRel hD F s'.s s.s := by
  have ex : ∀ y : D.X, ∃ t : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F y) (DegPre.famε k)), ∀ x, hD.xe x = y →
      IsSecPull hD.w (DegPre.famφ D' F x) (DegPre.famφ D F y) (DegPre.famε k) (prF hD F) (s'.s x) t := fun y => by
    obtain ⟨x, rfl⟩ := hD.xe.surjective y
    obtain ⟨t, ht⟩ := exists_secPush hD.w hD.w_gen D.P.isLB D'.P.isLB _ _ (DegPre.famε k) (prF hD F)
      (famφ_pr hD F (tf_over F) (prF_fst hD F) (prF_snd hD F) x) (s'.s x)
    refine ⟨t, fun x' e => ?_⟩
    obtain rfl := hD.xe.injective e
    exact ht
  choose s hs using ex
  exact ⟨⟨s, push_fe hD F hG k s' s fun x => hs _ x rfl⟩, fun x => hs _ x rfl⟩
end GlobalTheory.RigidSections
