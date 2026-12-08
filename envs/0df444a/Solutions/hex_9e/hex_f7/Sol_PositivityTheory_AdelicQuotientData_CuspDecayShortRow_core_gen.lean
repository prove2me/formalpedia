-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CuspDecayShortRow.core_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:45:46.77767+00:00
-- url     : https://prove2.me/submissions/890703f6-5b99-475a-b9df-8e462e024c51

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_11.hex_4c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CuspDecayShortRow
import Theorems.hex_b9.hex_ae.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_norm_pInf_posIdele
import Theorems.hex_0e.hex_bd.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_norm_pInf_posIdele_inv
import Theorems.hex_ed.hex_df.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_norm_diag_le
import Theorems.hex_a4.hex_9a.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_low
import Theorems.hex_cf.hex_41.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_chain
import Theorems.hex_ee.hex_40.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_combine
import Theorems.hex_29.hex_bd.Thm_PositivityTheory_AdelicQuotientData_CuspDecayShortRow_lam_prod
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_bf.hex_2e.Thm_GlobalTheory_CompanionTheory_CuspFinGL_cuspRapidDecaySiegelGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
theorem _root_.solution (hH : H0) (ha : 0 < a) (φ : Sm E a) (hφ : IsCuspForm φ)
    (hone : ∀ η : Fin a → E, η ≠ 0 → 1 ≤ ht (1 : GA E a) η)
    {ω : Set (GA E a)} (hω : IsCompact ω)
    (hωB : ω ⊆ (adelicBorel (K := E) (n := a) : Set (AdelicGLn.AdelicGL E a)))
    (hω1 : ∀ b ∈ ω, (GroundTheory.Global.IdeleGroup.ideleModule E (Matrix.GeneralLinearGroup.det b) : ℝ) = 1)
    {t : ℝ} (ht0 : 0 < t) {C1 C2 : Set (GA E a)} (h1 : IsCompact C1) (h2 : IsCompact C2) (F : GA E a → ℂ)
    (hdec : ∀ g (ξ : Fin a → E), ξ ≠ 0 → ∃ (b : GA E a) (r : Fin a → ℝ) (hr : ∀ i, 0 < r i) (kk xh : GA E a)
      (η : Fin a → E) (p q : GA E a) (y : GL (Fin a) (Cinf E)),
      b ∈ ω ∧ (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) ∧ ∏ i, r i = 1 ∧
      kk ∈ (maxCompact (K := E) (n := a)) ∧
      F g = φ.1 (b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * kk) ∧ η ≠ 0 ∧ ht g ξ = ht xh η ∧
      p ∈ C1 ∧ q ∈ C2 ∧ xh * p * infGL E a y * q = 1 ∧
      (y = GeneralLinearGroup.map (pInf E) (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a) ∨
       y = (GeneralLinearGroup.map (pInf E) (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a))⁻¹)) :
    Dec F := by
  intro M
  obtain ⟨B, N, hB, hlow⟩ := low hH h1 h2
  have hpos := (hH E a).1
  obtain ⟨C, hC⟩ := GlobalTheory.CompanionTheory.CuspFinGL.cuspRapidDecaySiegelGL E a φ hφ ω hω hωB hω1 t ht0
    (Pi.single (⟨a - 1, by omega⟩ : Fin a) ((N * M : ℕ) : ℝ) + Pi.single (⟨0, ha⟩ : Fin a) (-((N * M : ℕ) : ℝ)))
  set T := (max 1 t⁻¹) ^ a with hT
  have hT1 : 1 ≤ T := one_le_pow₀ (le_max_left _ _)
  have hT0 : 0 ≤ T := le_trans zero_le_one hT1
  refine ⟨max C 0 * ((T + 2 * T ^ 2) ^ N * B) ^ M, fun g ξ hξ => ?_⟩
  obtain ⟨b, r, hr, kk, xh, η, p, q, y, hb, hs, hprod, hk, hF, hη, hht, hp, hq, hone', hy⟩ := hdec g ξ hξ
  obtain ⟨c1, c2, c3, c4⟩ := chain ht0 ha r hr hs hprod
  rw [← hT] at c1 c2 c3 c4
  have hr0 : 0 < r ⟨0, ha⟩ := hr _
  have hrl : 0 < r ⟨a - 1, by omega⟩ := hr _
  have n1 : ‖(Matrix.of.symm (GeneralLinearGroup.map (pInf E)
      (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a)).val : LieI (InfinitePlace E) a)‖ ≤
      T * r ⟨0, ha⟩ :=
    norm_diag_le _ _ (by positivity) fun i => (norm_pInf_posIdele _ _).trans (c1 i)
  have n2 : ‖(Matrix.of.symm (GeneralLinearGroup.map (pInf E)
      (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a))⁻¹.val : LieI (InfinitePlace E) a)‖ ≤
      T / r ⟨a - 1, by omega⟩ := by
    have e : (GeneralLinearGroup.map (pInf E) (diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) : GA E a))⁻¹ =
        GeneralLinearGroup.map (pInf E) (diagUnits a (fun i => (posIdele (K := E) (r i) (hr i))⁻¹) : GA E a) := by
      rw [← map_inv, ← map_inv]; rfl
    rw [e]
    refine norm_diag_le _ _ (by positivity) fun i => (norm_pInf_posIdele_inv _ _).trans ?_
    rw [le_div_iff₀ hrl, inv_mul_le_iff₀ (hr i), mul_comm]
    exact c2 i
  have hyP : 1 + ‖(Matrix.of.symm y.val : LieI (InfinitePlace E) a)‖ +
      ‖(Matrix.of.symm y⁻¹.val : LieI (InfinitePlace E) a)‖ ≤
      1 + T * r ⟨0, ha⟩ + T / r ⟨a - 1, by omega⟩ := by
    rcases hy with rfl | rfl
    · linarith
    · rw [inv_inv]; linarith
  have hP0 : 0 < 1 + T * r ⟨0, ha⟩ + T / r ⟨a - 1, by omega⟩ := by positivity
  have hH0 : 0 ≤ ht g ξ := (hpos g ξ hξ).le
  have hlowb : 1 ≤ B * (1 + T * r ⟨0, ha⟩ + T / r ⟨a - 1, by omega⟩) ^ N * ht g ξ := by
    have h := hlow p hp q hq y xh η hη
    rw [hone', ← hht] at h
    calc (1 : ℝ) ≤ ht 1 η := hone η hη
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hyP N) hB) hH0
  have hPQ : (1 + T * r ⟨0, ha⟩ + T / r ⟨a - 1, by omega⟩) * (r ⟨a - 1, by omega⟩ / r ⟨0, ha⟩) ≤
      T + 2 * T ^ 2 := by
    have d1 : r ⟨a - 1, by omega⟩ / r ⟨0, ha⟩ ≤ T := by rw [div_le_iff₀ hr0]; exact c1 _
    have d2 : T * r ⟨a - 1, by omega⟩ ≤ T * T := mul_le_mul_of_nonneg_left c4 hT0
    have d3 : T / r ⟨0, ha⟩ ≤ T * T := by rw [div_le_iff₀ hr0]; nlinarith
    have e : (1 + T * r ⟨0, ha⟩ + T / r ⟨a - 1, by omega⟩) * (r ⟨a - 1, by omega⟩ / r ⟨0, ha⟩) =
        r ⟨a - 1, by omega⟩ / r ⟨0, ha⟩ + T * r ⟨a - 1, by omega⟩ + T / r ⟨0, ha⟩ := by
      field_simp
    rw [e]; nlinarith
  have hv : ‖F g‖ ≤ max C 0 * (r ⟨a - 1, by omega⟩ / r ⟨0, ha⟩) ^ (N * M) := by
    rw [hF]
    have := hC b hb r hr hs hprod kk hk
    rw [lam_prod ha r hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact combine (le_max_right _ _) hB hP0 (div_pos hrl hr0) hH0 hPQ hlowb hv
end PositivityTheory.AdelicQuotientData.CuspDecayShortRow
