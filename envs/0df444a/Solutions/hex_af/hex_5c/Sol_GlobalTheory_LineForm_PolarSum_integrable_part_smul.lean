-- Prove2me | solution 1 for GlobalTheory.LineForm.PolarSum.integrable_part_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:35:41.736481+00:00
-- url     : https://prove2.me/submissions/24918a67-1904-4aaa-8d3d-ffe6c4062409

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_a4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithVarComplexPointsCompact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_62.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralChernCombination
import Theorems.hex_88.hex_ea.Thm_GlobalTheory_LineForm_PolarSum_part_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolarSum
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
variable [MeasurableSpace M] [BorelSpace M]
namespace GlobalTheory.LineForm.PolarSum
theorem _root_.solution {g : M → ℝ} (t : ℝ) {α : A.Fld} (h : ∀ ε : ℤˣ, Integrable g (A.part α ε)) (ε : ℤˣ) :
    Integrable g (A.part ((t : ℂ) • α) ε) := by
  rcases le_total 0 t with ht | ht
  · rw [part_smul A t α ε ε t ht fun x => by ring]
    exact (h ε).smul_measure ENNReal.ofReal_ne_top
  · rw [part_smul A t α ε (-ε) (-t) (neg_nonneg.2 ht) fun x => by rw [Units.val_neg, Int.cast_neg]; ring]
    exact (h _).smul_measure ENNReal.ofReal_ne_top
end GlobalTheory.LineForm.PolarSum
