-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CuspDecayShortRow.dec_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:51:25.513402+00:00
-- url     : https://prove2.me/submissions/0660d6b8-1182-4b71-9da3-71984936aff7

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
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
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
theorem _root_.solution (hH : H0) {F : GA E a → ℂ} (hF : Dec F) (h : GA E a) : Dec fun g => F (g * h) := by
  obtain ⟨hpos, -, -, hcpt, -⟩ := hH E a
  obtain ⟨B, hB⟩ := hcpt {h} isCompact_singleton
  intro M
  obtain ⟨C, hC⟩ := hF M
  refine ⟨max C 0 * (max B 0) ^ M, fun g ξ hξ => ?_⟩
  have h1 : ht (g * h) ξ ≤ max B 0 * ht g ξ :=
    (hB h rfl g ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos g ξ hξ).le)
  calc ‖F (g * h)‖ ≤ C * ht (g * h) ξ ^ M := hC _ ξ hξ
    _ ≤ max C 0 * ht (g * h) ξ ^ M :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hpos _ ξ hξ).le _)
    _ ≤ max C 0 * (max B 0 * ht g ξ) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _ ξ hξ).le h1 M) (le_max_right _ _)
    _ = max C 0 * (max B 0) ^ M * ht g ξ ^ M := by ring
end PositivityTheory.AdelicQuotientData.CuspDecayShortRow
