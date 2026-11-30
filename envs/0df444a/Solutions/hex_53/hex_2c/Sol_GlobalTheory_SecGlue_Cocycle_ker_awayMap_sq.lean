-- Prove2me | solution 1 for GlobalTheory.SecGlue.Cocycle.ker_awayMap_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T20:53:39.152502+00:00
-- url     : https://prove2.me/submissions/a2b6b321-a87e-43ed-8aad-c537ae80935e

import Mathlib
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombIn
import Definitions.hex_f1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineCombinationIndependentOfChartStatement
import Definitions.hex_30.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineCombinationSquareZeroLiftsChartStatement
import Definitions.hex_b8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineCombinationInChartSpecMapComp
import Definitions.hex_6e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineCombinationInChartUnique
import Definitions.hex_1a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecHomExtOfLocalizationAwaySpanEqTop
import Definitions.hex_d5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftsAgreeOfCocycle
import Theorems.hex_8c.hex_e2.Thm_GlobalTheory_SecGlue_Cocycle_ker_awayMap_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecGlue GlobalTheory.SecGlue.Cocycle
namespace GlobalTheory.SecGlue.Cocycle
theorem _root_.solution {R R₀ : Type} [CommRing R] [CommRing R₀] (π : R →+* R₀)
    (h2 : RingHom.ker π ^ 2 = ⊥) (r : R) :
    RingHom.ker (Localization.awayMap π r) ^ 2 = ⊥ := by
  refine le_bot_iff.1 ((Ideal.pow_right_mono (ker_awayMap_le π r) 2).trans ?_)
  rw [← Ideal.map_pow, h2, Ideal.map_bot]
end GlobalTheory.SecGlue.Cocycle
