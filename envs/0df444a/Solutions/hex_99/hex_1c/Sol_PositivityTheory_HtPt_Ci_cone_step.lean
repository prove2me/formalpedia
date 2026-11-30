-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.cone_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:39:20.430133+00:00
-- url     : https://prove2.me/submissions/fc579f59-3d20-497b-8f11-703a49fa636a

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
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution [DecidableEq B] {Ω : Type} [Field Ω] (y : (Σ k, J k) → Ω) (c : (k : B) → J k)
    (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (q : Σ k, J k) :
    mConeMap y (MvPolynomial.X q * ∏ l ∈ Finset.univ.erase q.1, MvPolynomial.X ⟨l, c l⟩) =
      MvPolynomial.C (y q / y ⟨q.1, c q.1⟩) * mConeMap y (∏ l, MvPolynomial.X ⟨l, c l⟩) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q.1), map_mul, map_mul, ← mul_assoc]
  congr 1
  simp only [mConeMap, MvPolynomial.aeval_X]
  rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hy _)]
end PositivityTheory.HtPt.Ci
