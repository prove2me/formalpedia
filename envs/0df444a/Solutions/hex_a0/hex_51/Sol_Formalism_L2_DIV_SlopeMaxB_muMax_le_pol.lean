-- Prove2me | solution 1 for Formalism.L2.DIV.SlopeMaxB.muMax_le_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:38.708642+00:00
-- url     : https://prove2.me/submissions/f44acd8d-c37e-4015-a7bf-62f831841a23

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_3d.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_UniformSizeBoundOfOpenFamily
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_0e.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PStmtFree
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_ae.hex_78.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_ValueBounds_SlopeMaxB
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_b6.hex_21.Thm_Formalism_G0_TopsCount_a_nonneg
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_e0.hex_b4.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_r2
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_f2.hex_a0.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_L_le
import Theorems.hex_a0.hex_5c.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_TT_le
import Theorems.hex_f3.hex_70.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_le
import Theorems.hex_53.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_nonneg
import Theorems.hex_67.hex_7a.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_f_le
import Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_le
import Theorems.hex_59.hex_e8.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_one
import Theorems.hex_c1.hex_ae.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_log_rdE_bounds
import Theorems.hex_4c.hex_9e.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_m_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_a7.hex_35.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_pow_mono_P
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_sc_L_pos
import Theorems.hex_98.hex_02.Thm_Formalism_MainNotions_DIV_one_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_Lnk_f_le
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4a.hex_39.Thm_P2M_Formalism_BasicNotions_Scale_b__le_a_dfe498fada0b
import Theorems.hex_41.hex_51.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_Sc_le__5d62ad65d5b3
import Theorems.hex_d2.hex_0f.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__le_a_62edb3220a0a
import Theorems.hex_6f.hex_2e.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__nonneg_dfe184f8f012
import Theorems.hex_71.hex_05.Thm_PI_SzEatI_W_one_le_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.SlopeMaxB
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
namespace Formalism.L2.DIV.SlopeMaxB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : SizesAt L) (C CTu : ℝ)
    (hTu : ∀ u, Real.log ((D.mem u).A.T : ℝ) ≤ CTu * D.R.m * L.sc.L) (h : LocalQuadraticParts.FrobeniusExpansionCongruence L C) (u : D.what₂.Word) :
    ((D.fm u).lat 0).muMax ≤ |C| * (12 + 2 * |CTu|) * szPol L ^ 4 * L.sc.b := by
  obtain ⟨hN, -, hK, -, -, -, hQD, hTT, -, -, -, -, -, -, -, -, hDel, -, -, -, -, -, -⟩ := hS
  have hP := one_le_szPol L
  have hb := one_le_b L
  have hP0 : 0 ≤ szPol L := by linarith
  have hb0 : 0 ≤ L.sc.b := by linarith
  have hk1 := k_one hK
  have hr1 : 1 ≤ D.host.rdE := hQD.2.2.2.2.2.2.1
  obtain ⟨-, hr2⟩ := log_rdE_bounds hN hQD
  have hkP := k_le L
  have hfP := f_le L
  have hmP := m_le L
  have hLP := L_le L
  have hL0 := (sc_L_pos L).le
  have hf0 : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ LocalQuadraticParts.nTT D := Nat.cast_nonneg _
  have hTP : LocalQuadraticParts.nTT D ≤ szPol L := TT_le hTT
  have ha0 := a_nonneg L
  have haP := a_le L hK
  have hb'0 := b'_nonneg L
  have hb'P : L.sc.b' ≤ szPol L * L.sc.b := (b'_le_a L).trans haP
  have hSc0 := L.Sc_pos.le
  have hScP := Sc_le' hN hK hDel

  have hlkv : Real.log ((D.R.k : ℝ) * D.host.v) ≤ 3 * szPol L := by
    have hv : D.host.v = D.host.rdE / 2 := rfl
    have hle : (D.R.k : ℝ) * D.host.v ≤ (D.R.k : ℝ) * D.host.rdE := by
      rw [hv]; exact mul_le_mul_of_nonneg_left (by linarith) hk0
    have hpos : 0 < (D.R.k : ℝ) * D.host.v := by rw [hv]; positivity
    have e1 := Real.log_le_log hpos hle
    have e0 : Real.log ((D.R.k : ℝ) * D.host.rdE) = Real.log (D.R.k : ℝ) + Real.log D.host.rdE :=
      Real.log_mul (by linarith) (by linarith)
    rw [e0] at e1
    have e2 : Real.log (D.R.k : ℝ) ≤ D.R.k := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D.R.k by linarith); linarith
    linarith
  set lkv := Real.log ((D.R.k : ℝ) * D.host.v) with hlkvd
  set lT := Real.log ((D.mem u).A.T : ℝ) with hlTd
  have hlT0 : 0 ≤ lT := Real.log_natCast_nonneg _
  have hlTP : lT ≤ |CTu| * (szPol L * szPol L) := by
    refine (hTu u).trans ?_
    have e1 : CTu * D.R.m * L.sc.L ≤ |CTu| * D.R.m * L.sc.L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hm0) hL0
    have e2 : (D.R.m : ℝ) * L.sc.L ≤ szPol L * szPol L := mul_le_mul hmP hLP hL0 hP0
    have e3 := mul_le_mul_of_nonneg_left e2 (abs_nonneg CTu)
    calc CTu * D.R.m * L.sc.L ≤ |CTu| * D.R.m * L.sc.L := e1
      _ = |CTu| * ((D.R.m : ℝ) * L.sc.L) := by ring
      _ ≤ _ := e3
  have hc0 := abs_nonneg CTu
  have hlkv0 : 0 ≤ lkv := by
    apply Real.log_nonneg
    have hk5 : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
    have hkR : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk5
    have hv : D.host.v = D.host.rdE / 2 := rfl
    rw [hv]; nlinarith

  have q1 : LocalQuadraticParts.nTT D * L.sc.a * lkv ≤ szPol L * (szPol L * L.sc.b) * (3 * szPol L) :=
    mul_le_mul (mul_le_mul hTP haP ha0 hP0) hlkv hlkv0 (by positivity)
  have q2a : (D.R.k : ℝ) * lkv + lT ≤ szPol L * (3 * szPol L) + |CTu| * (szPol L * szPol L) :=
    add_le_add (mul_le_mul hkP hlkv hlkv0 hP0) hlTP
  have q2b : L.sc.b' + L.Sc ≤ 2 * (szPol L * L.sc.b) := by linarith
  have q2 : (D.R.f : ℝ) * (L.sc.b' + L.Sc) * ((D.R.k : ℝ) * lkv + lT) ≤
      szPol L * (2 * (szPol L * L.sc.b)) * (szPol L * (3 * szPol L) + |CTu| * (szPol L * szPol L)) :=
    mul_le_mul (mul_le_mul hfP q2b (by linarith) hP0) q2a (by positivity) (by positivity)
  have q3 : (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * L.sc.L ≤ szPol L * szPol L ^ 2 * szPol L :=
    mul_le_mul (mul_le_mul hfP (pow_le_pow_left₀ hk0 hkP 2) (by positivity) hP0) hLP hL0 (by positivity)
  have q10 : 0 ≤ LocalQuadraticParts.nTT D * L.sc.a * lkv := by positivity
  have q20 : 0 ≤ (D.R.f : ℝ) * (L.sc.b' + L.Sc) * ((D.R.k : ℝ) * lkv + lT) := by positivity
  have q30 : 0 ≤ (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * L.sc.L := by positivity
  have hsum : LocalQuadraticParts.nTT D * L.sc.a * lkv + (D.R.f : ℝ) * (L.sc.b' + L.Sc) * ((D.R.k : ℝ) * lkv + lT) +
      (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * L.sc.L ≤ (12 + 2 * |CTu|) * szPol L ^ 4 * L.sc.b := by
    have p34 : szPol L ^ 3 * L.sc.b ≤ szPol L ^ 4 * L.sc.b :=
      mul_le_mul_of_nonneg_right (pow_mono_P (L := L) (by norm_num)) hb0
    have p4 : szPol L ^ 4 ≤ szPol L ^ 4 * L.sc.b := le_mul_of_one_le_right (by positivity) hb
    have r1 : szPol L * (szPol L * L.sc.b) * (3 * szPol L) = 3 * (szPol L ^ 3 * L.sc.b) := by ring
    have r2 : szPol L * (2 * (szPol L * L.sc.b)) * (szPol L * (3 * szPol L) + |CTu| * (szPol L * szPol L)) =
        (6 + 2 * |CTu|) * (szPol L ^ 4 * L.sc.b) := by ring
    have r3 : szPol L * szPol L ^ 2 * szPol L = szPol L ^ 4 := by ring
    rw [r1] at q1; rw [r2] at q2; rw [r3] at q3
    have : (12 + 2 * |CTu|) * szPol L ^ 4 * L.sc.b =
        3 * (szPol L ^ 4 * L.sc.b) + (6 + 2 * |CTu|) * (szPol L ^ 4 * L.sc.b) + 3 * (szPol L ^ 4 * L.sc.b) := by ring
    have p40 : 0 ≤ szPol L ^ 4 * L.sc.b := by positivity
    linarith
  have h2 := (h u).2
  have e : C * LocalQuadraticParts.nTT D * L.sc.a * lkv + C * D.R.f * (L.sc.b' + L.Sc) * (D.R.k * lkv + lT) +
      C * D.R.f * (D.R.k : ℝ) ^ 2 * L.sc.L =
      C * (LocalQuadraticParts.nTT D * L.sc.a * lkv + (D.R.f : ℝ) * (L.sc.b' + L.Sc) * ((D.R.k : ℝ) * lkv + lT) +
      (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * L.sc.L) := by ring
  rw [e] at h2
  refine h2.trans ?_
  calc C * (LocalQuadraticParts.nTT D * L.sc.a * lkv + (D.R.f : ℝ) * (L.sc.b' + L.Sc) * ((D.R.k : ℝ) * lkv + lT) +
        (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * L.sc.L)
      ≤ |C| * (LocalQuadraticParts.nTT D * L.sc.a * lkv + (D.R.f : ℝ) * (L.sc.b' + L.Sc) * ((D.R.k : ℝ) * lkv + lT) +
        (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * L.sc.L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    _ ≤ |C| * ((12 + 2 * |CTu|) * szPol L ^ 4 * L.sc.b) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |C| * (12 + 2 * |CTu|) * szPol L ^ 4 * L.sc.b := by ring
end Formalism.L2.DIV.SlopeMaxB
