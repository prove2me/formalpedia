-- Prove2me | solution 1 for GlobalTheory.ampConst_of_rd_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:51:33.21313+00:00
-- url     : https://prove2.me/submissions/3ae072f3-f9f6-4fd4-a51a-22f28dd4b701

import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizesLargeOfPowerBounds
import Definitions.hex_c2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmpBoundsUniformOfInputs
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_ac.hex_fe.Thm_Formalism_MainNotions_BridgeLemma_numerical_constant_clause_bound
import Theorems.hex_fe.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_base_local
import Theorems.hex_8f.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_rank_eq_two_mul_add_two
import Theorems.hex_7a.hex_e0.Thm_Formalism_MainNotions_BridgeLemma_rank_lower_bound
import Theorems.hex_70.hex_e7.Thm_Formalism_MainNotions_BridgeLemma_superfactorial_pos
import Theorems.hex_2c.hex_a6.Thm_Formalism_MainNotions_BridgeLemma_volume_constant_main_estimate
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
noncomputable section
open GlobalTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.S.Cnt Formalism.FourierDecayAlt
open scoped ENNReal
namespace GlobalTheory
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 C1 CS C : ℝ)
    (hrd : D.host.rdE ≤ large₂.sc.b) (hC : CS + 1 + (1 + 2 * Cg) / 2 ≤ C) :
    VanishingOnXAndXPlusBranching.IntegralityFromMetric D large₂ C' Cl Cg cb Cu cT CT C0 C1 CS C := by
  unfold VanishingOnXAndXPlusBranching.IntegralityFromMetric
  intro hS hW
  unfold VanishingOnXAndXPlusBranching.adm11 UnitaryVolumeMass.stSchur at hS
  unfold VanishingOnXAndXPlusBranching.adm12 UnitaryVolumeMass.stWeyl at hW
  unfold VanishingOnXAndXPlusBranching.Conclusion1 UnitaryVolumeMass.stCONST
  intro hH0 τ w w' hTT θ hθ W hGW A hGS hdeg μsec hμ
  have hSch := hS hH0 τ w w' hTT θ hθ W hGW A hGS μsec hμ
  have hdimq : (Module.finrank ℂ W.Wq : ℝ) = vand (uS D w' τ) / superfactorial D.R.k :=
    hW τ w' W.Wq W.z' W.π' hGW.2.1
  have hF := superfactorial_pos D.R.k
  have hVu0 : 0 ≤ vand (uS D w' τ) := by
    have e : vand (uS D w' τ) = (Module.finrank ℂ W.Wq : ℝ) * superfactorial D.R.k := by
      rw [hdimq]; field_simp
    rw [e]; exact mul_nonneg (Nat.cast_nonneg _) hF.le
  rcases hVu0.lt_or_eq with hVu | hVu
  swap
  · have h0 : (Module.finrank ℂ W.Wq : ℝ) = 0 := by rw [hdimq, ← hVu, zero_div]
    have hM0 : MMv D w w' A μsec = 0 := by
      apply le_antisymm _ (by positivity)
      calc MMv D w w' A μsec ≤ _ := hSch
        _ = 0 := by rw [h0]; simp
    rw [hM0, mul_zero]
    positivity
  obtain ⟨hS0, -, -⟩ := hH0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hg1, hg1b, hg2, hg2b, -, -, -, hv1, -⟩ := hS0
  have hk6 := rank_lower_bound D
  have hm := rank_eq_two_mul_add_two D
  have hn : D.R.r = D.R.k + 2 * D.R.rS + 1 := by unfold Formalism.BasicNotions.Ranks.r; omega
  have hk1 : 1 ≤ D.R.k := by omega
  have hb1 : 1 ≤ large₂.sc.b := one_le_scale_base_local large₂
  have hv : 0 < D.host.v := by linarith
  have hT : (3 : ℝ) ≤ Formalism.MainNotions.S.Tr D w := by unfold Formalism.MainNotions.S.Tr; exact_mod_cast hTT.2.2.1
  have hT' : (3 : ℝ) ≤ Formalism.MainNotions.S.Tr D w' := by unfold Formalism.MainNotions.S.Tr; exact_mod_cast hTT.2.2.2.1
  have hkb : (1 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk1) hb1)
  have hgg1 : 1 ≤ gg D := by
    unfold gg; exact one_le_mul_of_one_le_of_one_le (hkb.trans hg1) (hkb.trans hg2)
  have hgpos : 0 < gg D := by linarith
  have hggb : gg D ≤ large₂.sc.b ^ (2 * Cg) := by
    unfold gg
    rw [show 2 * Cg = Cg + Cg by ring, Real.rpow_add (by linarith)]
    exact mul_le_mul hg1b hg2b (by linarith) (by positivity)
  have hL1 : 1 ≤ large₂.sc.L := by
    unfold Formalism.BasicNotions.Scale.L
    exact Real.one_le_rpow (le_of_lt large₂.sc.one_lt_alt) (le_of_lt large₂.sc.eps_pos)
  have h2v : 2 * D.host.v = D.host.rdE := by simp only [Formalism.BasicNotions.Host.v]; ring
  have hV : Real.log (2 * D.host.v) ≤ large₂.sc.L / 1 := by
    rw [div_one, h2v]
    calc Real.log D.host.rdE ≤ Real.log large₂.sc.b := Real.log_le_log (by linarith) hrd
      _ = large₂.sc.L := Real.log_exp _
  have hnum := numerical_constant_clause_bound D.R.rS D.R.m hm large₂.sc.b large₂.sc.L (2 * D.host.v) (gg D) (Formalism.MainNotions.S.Tr D w)
    (Formalism.MainNotions.S.Tr D w') 1 Cg CS C rfl hL1 (by linarith) hV hgg1 hggb (by linarith) (by linarith)
    (by norm_num; linarith)
  have hmain := volume_constant_main_estimate D.R.k D.R.rS D.R.m D.R.r hm hn hk1 D.host.v (gg D) (Formalism.MainNotions.S.Tr D w)
    (Formalism.MainNotions.S.Tr D w') (Module.finrank ℂ W.Wp) (vand (uS D w' τ)) (D.dsig τ)
    (large₂.sc.b ^ (CS * (D.R.m : ℝ) ^ 2)) (large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 2)) hv hgpos (by linarith)
    (by linarith) (Nat.cast_nonneg _) hVu (D.dsig_pos τ) hnum (by positivity)
  have hmm1 : D.R.m - 1 = 2 * D.R.rS + 1 := by omega
  have hmm2 : D.R.m * (D.R.m - 1) / 2 = (D.R.rS + 1) * (2 * D.R.rS + 1) := by
    rw [hmm1, hm, show (2 * D.R.rS + 2) * (2 * D.R.rS + 1) = 2 * ((D.R.rS + 1) * (2 * D.R.rS + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have ex1 : ((D.R.m : ℝ) - 1) * D.R.k + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2 =
      (((D.R.m - 1) * D.R.k + D.R.m * (D.R.m - 1) / 2 : ℕ) : ℝ) := by
    rw [hmm2, hmm1, hm]; push_cast; ring
  have ex2 : (D.R.k : ℝ) * D.R.m + (D.R.m : ℝ) * ((D.R.m : ℝ) - 1) / 2 =
      ((D.R.k * D.R.m + D.R.m * (D.R.m - 1) / 2 : ℕ) : ℝ) := by
    rw [hmm2, hm]; push_cast; ring
  have eX : Formalism.MainNotions.S.Tcrit D w' τ = (Formalism.FourierDecayAlt.Sz.TcritPow D.R.k D.R.m (Real.pi / D.host.v)
      (2 * D.host.v) (gg D) (D.dsig τ * superfactorial D.R.r) (vand (uS D w' τ))) ^ ((1 : ℝ) / D.R.k) := by
    unfold Formalism.MainNotions.S.Tcrit Formalism.FourierDecayAlt.Sz.TcritPow
    rw [show D.host.ka = Real.pi / D.host.v from rfl, ex1, ex2, Real.rpow_neg (div_nonneg Real.pi_pos.le hv.le), Real.rpow_natCast, Real.rpow_natCast,
      h2v]
    rfl
  have hTP : 0 ≤ Formalism.FourierDecayAlt.Sz.TcritPow D.R.k D.R.m (Real.pi / D.host.v)
      (2 * D.host.v) (gg D) (D.dsig τ * superfactorial D.R.r) (vand (uS D w' τ)) := by
    unfold Formalism.FourierDecayAlt.Sz.TcritPow
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.2 (pow_nonneg (div_nonneg Real.pi_pos.le hv.le) _))
      (Real.rpow_nonneg (by linarith) _)) (pow_nonneg hgpos.le _))
      (mul_nonneg (D.dsig_pos τ).le (superfactorial_pos _).le)) hVu.le
  have hk0 : (D.R.k : ℝ) ≠ 0 := by exact_mod_cast (show D.R.k ≠ 0 by omega)
  have eT : Formalism.MainNotions.S.Tcrit D w' τ ^ D.R.k = Formalism.FourierDecayAlt.Sz.TcritPow D.R.k D.R.m (Real.pi / D.host.v)
      (2 * D.host.v) (gg D) (D.dsig τ * superfactorial D.R.r) (vand (uS D w' τ)) := by
    rw [eX, ← Real.rpow_natCast, ← Real.rpow_mul hTP, one_div, inv_mul_cancel₀ hk0, Real.rpow_one]
  have e1 : normalizedLocalScale D w = (Real.exp 1 * Real.pi * (gg D ^ D.R.m)⁻¹ /
      (Formalism.MainNotions.S.Tr D w * D.R.k * D.host.v)) ^ D.R.k := by
    unfold normalizedLocalScale
    rw [Real.rpow_neg (le_of_lt hgpos), Real.rpow_natCast]
  have eP : tvPr D τ w' ^ D.R.k = Formalism.FourierDecayAlt.Sz.TcritPow D.R.k D.R.m (Real.pi / D.host.v)
      (2 * D.host.v) (gg D) (D.dsig τ * superfactorial D.R.r) (vand (uS D w' τ)) / Formalism.MainNotions.S.Tr D w' ^ D.R.k := by
    unfold tvPr
    rw [div_pow, eT]
  have hnv : 0 ≤ normalizedLocalScale D w := by rw [e1]; positivity
  have key := hmain
  rw [← e1, ← eP, ← hdimq, ← hdeg] at key
  calc ENNReal.ofReal (normalizedLocalScale D w) * MMv D w w' A μsec
      ≤ ENNReal.ofReal (normalizedLocalScale D w) * _ := by gcongr
    _ = ENNReal.ofReal (normalizedLocalScale D w * _) := (ENNReal.ofReal_mul hnv).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal key
end GlobalTheory
