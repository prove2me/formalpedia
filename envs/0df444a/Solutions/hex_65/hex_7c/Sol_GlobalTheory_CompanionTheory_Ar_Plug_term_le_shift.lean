-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.term_le_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:26.16537+00:00
-- url     : https://prove2.me/submissions/4d7f659b-a855-43cc-a950-83dfa5fa1f5a

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CountVolumePowerComparison
import Theorems.hex_0b.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Plug_logCard_pow_le
import Theorems.hex_a8.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Plug_logCard_mono
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Plug_natCast_shift_pow
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug
namespace GlobalTheory.CompanionTheory.Ar.Plug
theorem _root_.solution (D n d j k : ℕ) (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) {x y : ℕ∞} (h : x ≤ y ^ d) :
    (D.factorial : ℝ≥0∞) * GlobalTheory.CompHt.logCard x / (((n * d : ℕ) : ℝ≥0∞) * ((8 * k : ℕ) : ℝ≥0∞) ^ (D + 1)) ≤
      (D.factorial : ℝ≥0∞) * GlobalTheory.CompHt.logCard y / ((n : ℝ≥0∞) * ((8 * (k + j) : ℕ) : ℝ≥0∞) ^ (D + 1)) *
        ENNReal.ofReal ((1 + (j : ℝ) / k) ^ (D + 1)) := by
  set A : ℝ≥0∞ := ((8 * k : ℕ) : ℝ≥0∞) ^ (D + 1) with hA
  set A' : ℝ≥0∞ := ((8 * (k + j) : ℕ) : ℝ≥0∞) ^ (D + 1) with hA'
  set c : ℝ≥0∞ := ENNReal.ofReal ((1 + (j : ℝ) / k) ^ (D + 1)) with hc
  have hcA : A' = c * A := natCast_shift_pow D j k hk
  have hA0 : A ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have hAt : A ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hA'0 : A' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have hA't : A' ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hdt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hL : GlobalTheory.CompHt.logCard x ≤ (d : ℝ≥0∞) * GlobalTheory.CompHt.logCard y :=
    (logCard_mono h).trans (logCard_pow_le y hd)
  refine ENNReal.div_le_of_le_mul ?_
  have key : (D.factorial : ℝ≥0∞) * GlobalTheory.CompHt.logCard y / ((n : ℝ≥0∞) * A') * c * (((n * d : ℕ) : ℝ≥0∞) * A) =
      (D.factorial : ℝ≥0∞) * ((d : ℝ≥0∞) * GlobalTheory.CompHt.logCard y) := by
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hn0) (Or.inl hnt), Nat.cast_mul]
    calc _ = (D.factorial : ℝ≥0∞) * ((d : ℝ≥0∞) * GlobalTheory.CompHt.logCard y) * ((n : ℝ≥0∞)⁻¹ * n) * ((A')⁻¹ * (c * A)) := by
          ring
      _ = _ := by
          rw [← hcA, ENNReal.inv_mul_cancel hn0 hnt, ENNReal.inv_mul_cancel hA'0 hA't, mul_one, mul_one]
  rw [key]
  gcongr
end GlobalTheory.CompanionTheory.Ar.Plug
