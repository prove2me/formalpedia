-- Prove2me | solution 1 for GlobalTheory.AbCoh.SmallStepSurj.spMap_comp_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:54:47.304204+00:00
-- url     : https://prove2.me/submissions/24e183fa-3a6a-4536-a7ca-dd67c3f76db5

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupIdStatement
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGrpObjIsGrpPullbackOfIsPullbackStatement
import Definitions.hex_5a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallExtensionPrimitiveLiftStatement
import Definitions.hex_c9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullH1SurjectiveOfBijectiveStatement
import Definitions.hex_9f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinianLiftAxesWedge
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.AbCoh GlobalTheory.AbCoh.SmallStepSurj
namespace GlobalTheory.AbCoh.SmallStepSurj
theorem _root_.solution {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by
  rw [← Spec.map_comp]; rfl
end GlobalTheory.AbCoh.SmallStepSurj
