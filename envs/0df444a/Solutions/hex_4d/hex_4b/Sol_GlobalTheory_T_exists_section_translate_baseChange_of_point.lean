-- Prove2me | solution 1 for GlobalTheory.T.exists_section_translate_baseChange_of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:19.181497+00:00
-- url     : https://prove2.me/submissions/fd9c359d-4295-42d1-a822-2b7ee14299a6

import Mathlib
import Definitions.hex_e6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslateBaseChangeOfPoint
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_80.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslateBaseChangeOfPointStatement
import Theorems.hex_e0.hex_46.Thm_GlobalTheory_PrimitiveOverLocalRing_exists_section_translate
import Theorems.hex_c3.hex_0a.Thm_GlobalTheory_PrimitiveOverValuationRing_exists_section_translate
import Theorems.hex_e0.hex_37.Thm_GlobalTheory_TransBaseChange_exists_section_translate
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R R' : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (G : Over (Sp R)) [GrpObj G] (c : Sp R' ⟶ G.left), c ≫ G.hom = spMap ρ → ∃ (a : 𝟙_ (Over (Sp R')) ⟶ (Over.pullback (spMap ρ)).obj G) (Φ : pullback G.hom (spMap ρ) ⟶ (G ⊗ G).left), IsPullback Φ (pullback.snd G.hom (spMap ρ)) (snd G G).left c ∧ Φ ≫ (fst G G).left = pullback.fst G.hom (spMap ρ) ∧ (𝟙 ((Over.pullback (spMap ρ)).obj G) * (toUnit _ ≫ a)).left ≫ pullback.fst G.hom (spMap ρ) = Φ ≫ (fst G G * snd G G).left ∧ (𝟙 ((Over.pullback (spMap ρ)).obj G) * (toUnit _ ≫ a⁻¹)).left ≫ pullback.fst G.hom (spMap ρ) = Φ ≫ (fst G G * (snd G G)⁻¹).left := by
  first | exact @GlobalTheory.TransBaseChange.exists_section_translate | exact GlobalTheory.TransBaseChange.exists_section_translate | (intros; apply GlobalTheory.TransBaseChange.exists_section_translate <;> assumption)
end _root_.GlobalTheory.T
