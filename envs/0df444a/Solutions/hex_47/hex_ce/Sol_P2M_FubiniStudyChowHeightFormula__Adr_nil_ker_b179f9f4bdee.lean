-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_nil_ker_b179f9f4bdee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:19.889297+00:00
-- url     : https://prove2.me/submissions/4e47739f-1b84-4d54-aadd-16cfbcc361e6

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_7d.hex_54.Thm_P2M_FubiniStudyChowHeightFormula__Adr_isNilpotent_of_isNilDP_ce112894196f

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
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution {γ : DividedPowers I} (T : Thick γ s) : IsNilpotent (RingHom.ker T.π) := by
  have : RingHom.ker T.π = T.J := Ideal.ext T.ker
  rw [this]
  exact isNilpotent_of_isNilDP T.nil
end FubiniStudyChowHeightFormula₂.Adr
