-- Prove2me | solution 1 for GlobalTheory.DegAsm.parith_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:37:25.276188+00:00
-- url     : https://prove2.me/submissions/55c44e53-fed5-4668-9b98-0a787e9f424b

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PairBdNonneg
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_DegAsm_parith_bracket
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
namespace GlobalTheory.DegAsm
theorem _root_.solution (K : Type) [Field K] [NumberField K] (k g r T x x' : ℕ) (hr : 1 ≤ r) (A S S' : ℝ) (hA : 1 ≤ A)
    (hS : 1 ≤ S) (hS' : 1 ≤ S') (hx : 1 ≤ x) (hx' : 1 ≤ x') (hxA : (x : ℝ) ≤ A * S ^ 2) (hxA' : (x' : ℝ) ≤ A * S' ^ 2)
    (hT : 1 ≤ T) (hTA : (T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K ≤ A) (hc : cf K ≤ 4 * r) (hv : 1 ≤ Formalism.HermitianLatticesTheory.vInv K)
    (hsm : (32 / (g : ℝ)) ^ (k * Formalism.HermitianLatticesTheory.fDeg K) * ((4 * k * Formalism.HermitianLatticesTheory.fDeg K : ℕ) : ℝ) ^ (4 * Formalism.HermitianLatticesTheory.fDeg K) * A ^ 42 ≤ 1 / 2)
    (hco : 2 + 2 * ((20 * (Formalism.HermitianLatticesTheory.fDeg K : ℝ) * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ 2) ^ (2 * (Formalism.HermitianLatticesTheory.fDeg K : ℝ) * (6 + cf K)) *
      (2 * Formalism.HermitianLatticesTheory.vInv K) ^ Formalism.HermitianLatticesTheory.fDeg K) ≤ A ^ 183) :
    pairBd K k g r T x x' ≤ ((x : ℝ) * x') ^ ((k : ℝ) / 2) *
      (((A * S ^ 2) * (A * S' ^ 2)) ^ (96 * r + 183) * (S * S') ^ (14 * k)) := by
  unfold pairBd
  simp only []
  generalize Formalism.HermitianLatticesTheory.fDeg K = f at *
  generalize cf K = c at *
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1' : (1 : ℝ) ≤ x' := by exact_mod_cast hx'
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hD1 : (1 : ℝ) ≤ (T : ℝ) ^ (2 * f) := one_le_pow₀ hT1
  have hDA : (T : ℝ) ^ (2 * f) ≤ A ^ 2 := by rw [mul_comm, pow_mul]; gcongr
  generalize (T : ℝ) ^ (2 * f) = D at *
  have hD0 : 0 ≤ D := by linarith
  have hxx : (1 : ℝ) ≤ (x : ℝ) * x' := one_le_mul_of_one_le_of_one_le hx1 hx1'
  have hY1 : (1 : ℝ) ≤ (x : ℝ) * x' * D ^ 2 := one_le_mul_of_one_le_of_one_le hxx (one_le_pow₀ hD1)
  have hYA : (x : ℝ) * x' * D ^ 2 ≤ A ^ 6 * (S * S') ^ 2 := by
    calc _ ≤ (A * S ^ 2) * (A * S' ^ 2) * (A ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have hDY : D * x * x' ≤ ((x : ℝ) * x' * D ^ 2) ^ 7 := by
    refine le_trans ?_ (le_self_pow₀ hY1 (by norm_num))
    have : D ≤ D ^ 2 := le_self_pow₀ hD1 (by norm_num)
    calc D * x * x' = x * x' * D := by ring
      _ ≤ _ := by gcongr
  generalize (x : ℝ) * x' * D ^ 2 = Y at *
  have hY0 : 0 ≤ Y := by linarith
  have hv0 : 0 ≤ Formalism.HermitianLatticesTheory.vInv K := by linarith
  have hSS : 1 ≤ S * S' := one_le_mul_of_one_le_of_one_le hS hS'
  have hS2 : 1 ≤ S ^ 2 := one_le_pow₀ hS
  have hS2' : 1 ≤ S' ^ 2 := one_le_pow₀ hS'
  have hZ : 1 ≤ (S * S') ^ 14 := one_le_pow₀ hSS
  set V := (A * S ^ 2) * (A * S' ^ 2) with hV
  have hVe : V = A ^ 2 * (S * S') ^ 2 := by rw [hV]; ring
  have hSS2 : 1 ≤ (S * S') ^ 2 := one_le_pow₀ hSS
  have hAV : A ≤ V := by
    rw [hVe]
    calc A = A * 1 := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hA (by norm_num)
  have hYV : Y ≤ V ^ 3 := by
    refine le_trans hYA ?_
    rw [hVe, mul_pow (A ^ 2), ← pow_mul]
    gcongr
    exact le_self_pow₀ hSS2 (by norm_num)
  have h1 : Y ^ (6 * (r : ℝ) + 10 + 4 * c) ≤ V ^ (96 * r) := by
    calc _ ≤ Y ^ ((32 * r : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hY1; push_cast; linarith
      _ = Y ^ (32 * r) := Real.rpow_natCast _ _
      _ ≤ (V ^ 3) ^ (32 * r) := by gcongr
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hB := parith_bracket k
    ((20 * (f : ℝ) * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ 2) ^ (2 * (f : ℝ) * (6 + c)) * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ f)
    ((32 / (g : ℝ)) ^ (k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * f) * Y ^ 7)
    ((2 / (g : ℝ)) ^ (k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * f) * D * x * x') ((S * S') ^ 14)
    (by positivity) (by positivity) (by positivity)
    (by
      rw [mul_assoc _ D, mul_assoc _ (D * x)]
      gcongr
      norm_num)
    hZ
    (by
      calc _ ≤ (32 / (g : ℝ)) ^ (k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * f) * (A ^ 6 * (S * S') ^ 2) ^ 7 := by gcongr
        _ = ((32 / (g : ℝ)) ^ (k * f) * ((4 * k * f : ℕ) : ℝ) ^ (4 * f) * A ^ 42) * (S * S') ^ 14 := by ring
        _ ≤ _ := by gcongr)
  have hB' := le_trans hB (mul_le_mul_of_nonneg_right (le_trans hco (pow_le_pow_left₀ (by linarith) hAV 183))
    (by positivity))
  have hV0 : 0 ≤ V := by linarith
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ V ^ (96 * r) * (V ^ 183 * ((S * S') ^ 14) ^ k) := mul_le_mul h1 hB' (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, pow_add V, ← mul_assoc]
end GlobalTheory.DegAsm
