-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.birational_of_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:50:35.535196+00:00
-- url     : https://prove2.me/submissions/7ad0d4d9-58d7-4423-b4db-9c8be439767f

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_c1.hex_5a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiField
import Theorems.hex_02.hex_8e.Thm_PositivityTheory_HtPt_Ci_exists_homog_val
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_a5.hex_7a.Thm_PositivityTheory_HtPt_Gf_aeval_mon
import Theorems.hex_4b.hex_1b.Thm_PositivityTheory_HtPt_Gf_hom_mon
import Theorems.hex_e5.hex_d0.Thm_PositivityTheory_HtPt_Gf_hom_mul
import Theorems.hex_c7.hex_3d.Thm_PositivityTheory_HtPt_Gf_hom_of_eq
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
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
open MvPolynomial PositivityTheory.HtPt.Gf
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)] {K : Type} [Field K]
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution {w : (Σ k, J k) → K} {c : ∀ k, J k} (hc : ∀ k, w ⟨k, c k⟩ = 1)
    (hfr : ∀ s : K, ∃ f g : MRing J, aeval w g ≠ 0 ∧ aeval w f = s * aeval w g) : Birational w := by
  intro s
  have hm : ∀ e, aeval w (mon c e) = 1 := fun e => by simp [aeval_mon, hc]
  obtain ⟨f, g, h0, h⟩ := hfr s
  obtain ⟨N, f', h1, h2⟩ := exists_homog_val hc f
  obtain ⟨M, g', h3, h4⟩ := exists_homog_val hc g
  refine ⟨fun _ => N + M, f' * mon c (fun _ => M), g' * mon c (fun _ => N), hom_mul h1 (hom_mon _ _),
    hom_of_eq (hom_mul h3 (hom_mon _ _)) fun k => add_comm _ _, ?_, ?_⟩
  · rwa [map_mul, hm, h4, mul_one]
  · rw [map_mul, map_mul, hm, hm, h2, h4, mul_one, mul_one, h]
end PositivityTheory.HtPt.Ci
