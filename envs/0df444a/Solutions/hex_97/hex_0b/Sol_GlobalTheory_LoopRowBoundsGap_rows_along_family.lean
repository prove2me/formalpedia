-- Prove2me | solution 1 for GlobalTheory.LoopRowBoundsGap.rows_along_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:18:38.843807+00:00
-- url     : https://prove2.me/submissions/d3719046-9452-4212-8860-d05bdeddf863

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_4f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsWordLetters
import Definitions.hex_59.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsRawMassAndGenusMassStatement
import Definitions.hex_f1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowCountsUniformConstantsFamiliesStatement
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdmissibleFamilySatisfiesRowEstimatesStatement
import Definitions.hex_b3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeBoundsUniformLargeGapFamiliesStatement
import Definitions.hex_85.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TcritLowOfDsig
import Definitions.hex_d9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopRowBoundsAlongFamilyLargeGaps
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_67.hex_2d.Thm_Formalism_L2_SG_Pf_admitted_c3
import Theorems.hex_74.hex_57.Thm_Formalism_L2_SG_Pf_admitted_c4
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_dd.hex_87.Thm_GlobalTheory_CritLevelGap_along_family
import Theorems.hex_3b.hex_8f.Thm_GlobalTheory_CritLevel_along_family
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_LoopV_Cover_Deep_trans
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_c9.hex_b1.Thm_GlobalTheory_T_admissible_family_satisfies_row_estimates
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_T_amplitude_bounds_uniform_large_gap_families
import Theorems.hex_8e.hex_dd.Thm_GlobalTheory_T_rowCounts_uniform_constants_families
import Theorems.hex_6b.hex_a2.Thm_GlobalTheory_T_rows_raw_mass_and_genus_mass
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂ Formalism.L2.SG.RowsU
noncomputable section
open GlobalTheory GlobalTheory.LoopRowBoundsGap
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopRowBoundsGap
theorem _root_.solution : Formalism.HermitianLatticesTheory.SiegelMassRatio → GlobalTheory.GapIn.Hyp → BpJoin.ThmBpDS → ∀ Cg cb Cu cT CT C0 A C1 cV CGam : ℝ, ∃ C₀ thr : ℝ, ∀ (eps : ℝ) (Fm : FamP eps), Fm.CGam = CGam → thr ≤ sC' Fm → thr ≤ sCl Fm → PX.RanksF Fm C0 Cg cb Cu cT CT → (OwnEv Fm fun C' Cl x i => Cnt.Hyp0 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 → ∀ u, UnitaryVolumeMass.FormAt (Fm.D x i) u) ∧ ∀ (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1), rows_TiesF Fm C1 X Y → (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairTermInjective (X x hx i) (Y x hx i u u')) → (∀ x (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairBetaLattice (Fm.D x i) u u') → (OwnEv Fm fun C' Cl x i => ∀ (hx : Fm.x1 < x) u u', VanishingOnXAndXPlus.TermVolumeSmallCellBound (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1 (Y x hx i u u') C' Cl Cg cb Cu cT CT C0 A cV) → ∀ C ≥ C₀, OwnEv Fm fun C' Cl x i => ∀ (hx : Fm.x1 < x) u u', Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A → RowsND (X x hx i) (Y x hx i u u') C ∧ RowsDeg (X x hx i) (Y x hx i u u') C ∧ RowsOne (X x hx i) (Y x hx i u u') C := by
  intro hSMR hH hBp Cg cb Cu cT CT C0 A C1 cV CGam
  obtain ⟨c3, cH, cS, c4, thr1, HC⟩ := GlobalTheory.T.rowCounts_uniform_constants_families hSMR Cg cb Cu cT CT C0 A
  obtain ⟨Ca, C2, Ch, thr2, hCa, hCh, HA⟩ := GlobalTheory.T.amplitude_bounds_uniform_large_gap_families hSMR hH hBp Cg cb Cu cT CT C0 A C1
  let U : UC := ⟨c3, cH, cV, cS, c4, fun _ => Ca, fun _ => C2, fun _ => Ch⟩
  refine ⟨c0U CT A C0 CGam U, max 40 (max thr1 thr2), fun eps Fm hG hs hl hR => ?_⟩
  have hs1 : thr1 ≤ sC' Fm := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hl1 : thr1 ≤ sCl Fm := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have hs2 : thr2 ≤ sC' Fm := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hl2 : thr2 ≤ sCl Fm := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  have h40 : 40 ≤ sCl Fm := (le_max_left _ _).trans hl
  have h3 : VanishingOnXAndXPlusMass.Conclusion3Family Fm := fun x _ i u => GlobalTheory.T.rows_raw_mass_and_genus_mass (Fm.D x i) u
  obtain ⟨a10a, a6, a7, a8, a10b, hform⟩ :=
    GlobalTheory.CritLevelGap.along_family hH.2.2.2 eps Fm Cg cb Cu cT CT C0 A h40 hR h3
  refine ⟨hform, fun X Y hT hTI hBL hVol C hC => ?_⟩
  obtain ⟨LocalHeightDeterminant, H27, H4, H21⟩ := HC eps Fm hs1 hl1
  have hU : UAdm Fm C1 X Y Cg cb Cu cT CT C0 A U :=
    ⟨LocalHeightDeterminant, H27, hVol, H4, H21, fun Cpr => ⟨hCh, hCa, fun δ hδ => HA eps Fm hs2 hl2 hR Cpr δ hδ⟩⟩
  exact GlobalTheory.T.admissible_family_satisfies_row_estimates eps Fm C1 X Y Cg cb Cu cT CT C0 A a10a a6 a7 a8 a10b hT hTI hBL U hU C (by rw [hG]; exact hC)
end GlobalTheory.LoopRowBoundsGap
