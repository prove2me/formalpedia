-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TrivFlat.trivLocusFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T20:57:58.711533+00:00
-- url     : https://prove2.me/submissions/33f511c2-9505-4a8f-9c6a-1f988a708478

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_10.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SpecMapAppFromSpec
import Theorems.hex_3b.hex_06.Thm_GlobalTheory_CompanionTheory_TrivFlat_flat_of_gens
import Theorems.hex_a7.hex_d9.Thm_GlobalTheory_CompanionTheory_TrivFlat_few_gens
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TrivFlat
namespace GlobalTheory.CompanionTheory.TrivFlat
theorem _root_.solution : FewEquations → CIFlat → TrivLocusFlat := by
  intro hF hCI S _ A Y Z _ g hab hsmA hsmY N hN i hi hqf
  haveI : IsClosedImmersion i.left := hi.1
  have e : i.left ≫ Y.hom = Z.hom := Over.w i
  haveI : LocallyQuasiFinite (i.left ≫ Y.hom) := e ▸ hqf
  have h := flat_of_gens hCI Y.hom i.left g
    (fun V hV O _ _ _ φ hne => few_gens hF A Y Z g hab hsmA N hN i hi hV O φ hne)
  exact e ▸ h
end GlobalTheory.CompanionTheory.TrivFlat
