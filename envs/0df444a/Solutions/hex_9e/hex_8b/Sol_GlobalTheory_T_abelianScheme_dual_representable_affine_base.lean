-- Prove2me | solution 1 for GlobalTheory.T.abelianScheme_dual_representable_affine_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:26:56.262717+00:00
-- url     : https://prove2.me/submissions/72af2927-c395-499e-bf81-113a76b7c8c6

import Mathlib
import Definitions.hex_81.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDualRepresentableAffineBase
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_0e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDualRepresentableAffineBaseStatement
import Theorems.hex_d6.hex_bf.Thm_GlobalTheory_DualCon_hasRep_affine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → HasRep A g (𝟙_ _) := by
  first | exact @GlobalTheory.DualCon.hasRep_affine | exact GlobalTheory.DualCon.hasRep_affine | (intros; apply GlobalTheory.DualCon.hasRep_affine <;> assumption)
end _root_.GlobalTheory.T
