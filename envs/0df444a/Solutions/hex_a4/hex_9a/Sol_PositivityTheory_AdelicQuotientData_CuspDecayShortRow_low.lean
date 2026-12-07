-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CuspDecayShortRow.low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:48:57.10486+00:00
-- url     : https://prove2.me/submissions/f9f82db9-7477-43f8-9874-38e4fc061814

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_11.hex_4c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CuspDecayShortRow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.CuspDecayShortRow
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.AdelicQuotientData.CuspDecayShortRow
theorem _root_.solution (hH : H0) {C1 C2 : Set (GA E a)} (h1 : IsCompact C1) (h2 : IsCompact C2) :
    ∃ B : ℝ, ∃ N : ℕ, 0 ≤ B ∧ ∀ p ∈ C1, ∀ q ∈ C2, ∀ (y : GL (Fin a) (Cinf E)) (g : GA E a) ξ, ξ ≠ 0 →
      ht (g * p * infGL E a y * q) ξ ≤ B * (1 + ‖(Matrix.of.symm y.val : LieI (InfinitePlace E) a)‖ +
        ‖(Matrix.of.symm y⁻¹.val : LieI (InfinitePlace E) a)‖) ^ N * ht g ξ := by
  obtain ⟨hpos, -, -, hcpt, -, ⟨B0, N, hB0, h6⟩, -⟩ := hH E a
  obtain ⟨B1, hB1⟩ := hcpt C1 h1
  obtain ⟨B2, hB2⟩ := hcpt C2 h2
  refine ⟨max B2 0 * B0 * max B1 0, N, by positivity, fun p hp q hq y g ξ hξ => ?_⟩
  have e1 : ht (g * p * infGL E a y * q) ξ ≤ max B2 0 * ht (g * p * infGL E a y) ξ :=
    (hB2 q hq _ ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos _ ξ hξ).le)
  have e2 := h6 y⁻¹ (g * p * infGL E a y) ξ hξ
  rw [inv_inv, mul_assoc (g * p), ← map_mul, mul_inv_cancel, map_one, mul_one] at e2
  have e3 : ht (g * p) ξ ≤ max B1 0 * ht g ξ :=
    (hB1 p hp _ ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos _ ξ hξ).le)
  have hS : 1 + ‖(Matrix.of.symm y⁻¹.val : LieI (InfinitePlace E) a)‖ + ‖(Matrix.of.symm y.val : LieI (InfinitePlace E) a)‖ =
      1 + ‖(Matrix.of.symm y.val : LieI (InfinitePlace E) a)‖ + ‖(Matrix.of.symm y⁻¹.val : LieI (InfinitePlace E) a)‖ := by ring
  rw [hS] at e2
  have hP : 0 ≤ (1 + ‖(Matrix.of.symm y.val : LieI (InfinitePlace E) a)‖ +
        ‖(Matrix.of.symm y⁻¹.val : LieI (InfinitePlace E) a)‖) ^ N := by positivity
  calc ht (g * p * infGL E a y * q) ξ ≤ max B2 0 * ht (g * p * infGL E a y) ξ := e1
    _ ≤ max B2 0 * (B0 * (1 + ‖(Matrix.of.symm y.val : LieI (InfinitePlace E) a)‖ +
        ‖(Matrix.of.symm y⁻¹.val : LieI (InfinitePlace E) a)‖) ^ N * ht (g * p) ξ) :=
        mul_le_mul_of_nonneg_left e2 (le_max_right _ _)
    _ ≤ max B2 0 * (B0 * (1 + ‖(Matrix.of.symm y.val : LieI (InfinitePlace E) a)‖ +
        ‖(Matrix.of.symm y⁻¹.val : LieI (InfinitePlace E) a)‖) ^ N * (max B1 0 * ht g ξ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (mul_nonneg hB0 hP)) (le_max_right _ _)
    _ = _ := by ring
end PositivityTheory.AdelicQuotientData.CuspDecayShortRow
