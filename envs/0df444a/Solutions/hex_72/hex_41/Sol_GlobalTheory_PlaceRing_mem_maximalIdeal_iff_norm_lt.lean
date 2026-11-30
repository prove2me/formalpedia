-- Prove2me | solution 1 for GlobalTheory.PlaceRing.mem_maximalIdeal_iff_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:31:47.926009+00:00
-- url     : https://prove2.me/submissions/36457e7b-aaf3-4b01-adab-a84599707175

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaximalIdealIffNormLt
import Theorems.hex_46.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugatePlaceEigen_valuation_coe_eq_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceRing
open IsDedekindDomain NumberField ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen GlobalTheory.EigenLieCompare
namespace GlobalTheory.PlaceRing
theorem _root_.solution (p : ℕ) [Fact p.Prime] (x : 𝓞_ℂ_[p]) :
    x ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] ↔ ‖(x : ℂ_[p])‖ < 1 := by
  have hv : (Valued.v : Valuation ℂ_[p] _).Integers 𝓞_ℂ_[p] :=
    Valuation.valuationSubring.integers _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one, ← ne_eq,
    ← (hv.map_le_one x).lt_iff_ne]
  change Valued.v (x : ℂ_[p]) < 1 ↔ _
  rw [← GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen.valuation_coe_eq_norm, NNReal.coe_lt_one]
end GlobalTheory.PlaceRing
