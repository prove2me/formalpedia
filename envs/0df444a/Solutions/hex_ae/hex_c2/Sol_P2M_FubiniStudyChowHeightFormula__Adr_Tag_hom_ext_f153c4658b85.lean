-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_Tag_hom_ext_f153c4658b85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:59:31.097257+00:00
-- url     : https://prove2.me/submissions/dafa6357-32ea-4f20-9233-10ed53dab249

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
theorem _root_.solution {S T : Tag γ s U} {f g : S ⟶ T} (h : f.f = g.f) : f = g := Tag.Hom.ext h
end Tag
end FubiniStudyChowHeightFormula₂.Adr
