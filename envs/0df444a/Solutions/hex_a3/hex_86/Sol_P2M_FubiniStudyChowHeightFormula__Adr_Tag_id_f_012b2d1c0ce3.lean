-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_Tag_id_f_012b2d1c0ce3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:59:26.776824+00:00
-- url     : https://prove2.me/submissions/e9908f35-856b-4a13-8a6d-a156e97306cc

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF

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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}}
variable {γ : DividedPowers I} {s : X ⟶ Sp R} {K : Type} {U : K → X.Opens}
namespace FubiniStudyChowHeightFormula₂.Adr
namespace Tag
theorem _root_.solution (S : Tag γ s U) : Tag.Hom.f (𝟙 S) = 𝟙 S.T := rfl
end Tag
end FubiniStudyChowHeightFormula₂.Adr
