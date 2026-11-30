-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.chartEval_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:59:33.953842+00:00
-- url     : https://prove2.me/submissions/e0431f8d-e61e-4c21-9e1f-cb1d9b4f52e2

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_f6.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUniqueStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Definitions.hex_ef.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiCurveIn
import Theorems.hex_d6.hex_67.Thm_PositivityTheory_HtPt_Ci_exists_homog
import Theorems.hex_ba.hex_84.Thm_PositivityTheory_HtPt_Ci_cone_X_eq_zero
import Theorems.hex_d5.hex_31.Thm_PositivityTheory_HtPt_Ci_ne_zero_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution {Ω K : Type} [Field Ω] [Field K] {y : (Σ k, J k) → Ω} {w : (Σ k, J k) → K}
    (h : mCoordIdeal y ≤ mCoordIdeal w) (c : (k : B) → J k) (hw : ∀ k, w ⟨k, c k⟩ ≠ 0) (f : MRing J)
    (hf : chartEval y c f = 0) : chartEval w c f = 0 := by
  obtain ⟨N, g, h1, h2⟩ := exists_homog y w c (fun k => ne_zero_of_le h (hw k)) hw f
  rw [hf, map_zero, zero_mul] at h1
  have h3 : mConeMap w g = 0 := h h1
  rw [h2, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact MvPolynomial.C_eq_zero.1 h3
  · have h4 := pow_eq_zero_iff'.1 h3
    rw [map_prod, Finset.prod_eq_zero_iff] at h4
    obtain ⟨⟨k, -, hk⟩, -⟩ := h4
    exact absurd ((cone_X_eq_zero w _).1 hk) (hw k)
end PositivityTheory.HtPt.Ci
