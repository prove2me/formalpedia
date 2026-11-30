-- Prove2me | solution 1 for Formalism.MainNotions.J.fN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:11:49.704608+00:00
-- url     : https://prove2.me/submissions/8612ba27-e9be-457d-9045-d6411d15bf4c

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_51.hex_b1.Thm_Formalism_MainNotions_J_scale_rpow_le_self_of_le_one
import Theorems.hex_04.hex_ea.Thm_Formalism_MainNotions_J_Xpp_eq
import Theorems.hex_88.hex_d7.Thm_Formalism_MainNotions_J_one_le_Xp
import Theorems.hex_c0.hex_53.Thm_Formalism_MainNotions_J_n_pos
import Theorems.hex_a4.hex_87.Thm_Formalism_MainNotions_J_th_bounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.J
theorem _root_.solution (hN : SizeN L) (hEta : SizeEta L) (hNodes : SizeNodes L) :
    (D.R.f : ℝ) * D.R.N D.R.m * Real.log ((D.R.f : ℝ) * D.R.N D.R.m) ≤ 10 * L.sc.X'' D.R.n ∧
    0 ≤ (D.R.f : ℝ) * D.R.N D.R.m * Real.log ((D.R.f : ℝ) * D.R.N D.R.m) := by
  have hx1 := L.sc.one_lt_alt
  have hx : 0 < L.sc.x := by linarith
  have hb := th_bounds L
  unfold SizeN at hN
  unfold SizeEta at hEta
  unfold SizeNodes at hNodes
  have hn1 : (1 : ℝ) ≤ D.R.n := by exact_mod_cast n_pos D.R
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hN2n : 2 ≤ D.R.N D.R.m := by
    have h2 := D.R.two_le_m
    show 2 ≤ D.R.k + D.R.m * (D.R.t + 1)
    have h3 : D.R.m ≤ D.R.m * (D.R.t + 1) :=
      le_trans (le_of_eq (mul_one D.R.m).symm) (Nat.mul_le_mul_left _ (by omega))
    exact le_trans h2 (le_trans h3 (Nat.le_add_left _ _))
  have hN1 : (1 : ℝ) ≤ D.R.N D.R.m := by
    have : (2 : ℝ) ≤ D.R.N D.R.m := by exact_mod_cast hN2n
    linarith
  have ht1 : (1 : ℝ) ≤ D.R.t := by
    obtain ⟨j, hj⟩ := D.R.t_odd
    have : 1 ≤ D.R.t := by omega
    exact_mod_cast this
  have heta1 : 1 ≤ L.etaSz := le_trans ht1 hEta.1
  have heta0 : 0 < L.etaSz := by linarith
  have hNeta : (D.R.N D.R.m : ℝ) ≤ L.etaSz := by
    have h1 := hNodes.2.2.2.2.2.2
    have hp : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have h2 : (D.R.N D.R.m : ℝ) ≤ (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 10 :=
      le_mul_of_one_le_right (by linarith) hp
    have h3 : L.etaSz / D.R.m ≤ L.etaSz := div_le_self heta0.le (by linarith)
    linarith
  have hlogeta : L.etaSz ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) :=
    (Real.log_le_iff_le_exp heta0).mp hEta.2.2.1
  have hq : L.sc.x ^ (L.sc.eps / 4) ≤ L.sc.x ^ (L.sc.eps / 3) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le hb.2.2.2.2.2
  have hNX : (D.R.N D.R.m : ℝ) ≤ L.sc.X' := by
    unfold Scale.X'
    calc (D.R.N D.R.m : ℝ) ≤ L.etaSz := hNeta
      _ ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) := hlogeta
      _ ≤ Real.exp (L.sc.x ^ (L.sc.eps / 3)) := Real.exp_le_exp.mpr hq
  have hlogn : Real.log (D.R.n : ℝ) ≤ 3 * Real.log L.sc.x := by
    have h1 : Real.log (D.R.n : ℝ) ≤ Real.log (L.sc.x ^ (2 + 8 * L.sc.eps + szTh L)) :=
      Real.log_le_log (by linarith) hN.2
    rw [Real.log_rpow hx] at h1
    have h2 : 0 ≤ Real.log L.sc.x := Real.log_nonneg hx1.le
    have h3 := mul_le_mul_of_nonneg_right hb.2.2.2.1 h2
    linarith
  have hlogN : Real.log (D.R.N D.R.m : ℝ) ≤ L.sc.x := by
    calc Real.log (D.R.N D.R.m : ℝ) ≤ Real.log L.etaSz := Real.log_le_log (by linarith) hNeta
      _ ≤ L.sc.x ^ (L.sc.eps / 4) := hEta.2.2.1
      _ ≤ L.sc.x := scale_rpow_le_self_of_le_one L.sc hb.2.2.2.2.1
  have hf : (D.R.f : ℝ) = 2 * D.R.n := by
    simp only [Ranks.f, Nat.cast_mul, Nat.cast_ofNat]
  have hlx : Real.log L.sc.x ≤ L.sc.x - 1 := Real.log_le_sub_one_of_pos hx
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn0 : (D.R.n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h2n0 : 2 * (D.R.n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hN0 : (D.R.N D.R.m : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hlog : Real.log (2 * (D.R.n : ℝ) * D.R.N D.R.m) ≤ 4 * L.sc.x := by
    rw [Real.log_mul h2n0 hN0, Real.log_mul two_ne_zero hn0]
    linarith
  have hprod1 : (1 : ℝ) ≤ 2 * D.R.n * D.R.N D.R.m :=
    one_le_mul_of_one_le_of_one_le (by linarith) hN1
  have hlog0 : 0 ≤ Real.log (2 * (D.R.n : ℝ) * D.R.N D.R.m) := Real.log_nonneg hprod1
  have hXpp := Xpp_eq L.sc D.R.n (n_pos D.R)
  have hX1 := one_le_Xp L.sc
  rw [hf]
  refine ⟨?_, mul_nonneg (by positivity) hlog0⟩
  rw [hXpp]
  have hA : 2 * (D.R.n : ℝ) * D.R.N D.R.m ≤ 2 * D.R.n * L.sc.X' :=
    mul_le_mul_of_nonneg_left hNX (by positivity)
  have hB := mul_le_mul hA hlog hlog0 (mul_nonneg (by positivity) (by linarith : (0 : ℝ) ≤ L.sc.X'))
  have hpos : 0 ≤ L.sc.X' * L.sc.x * D.R.n :=
    mul_nonneg (mul_nonneg (by linarith) hx.le) (by linarith)
  calc 2 * (D.R.n : ℝ) * D.R.N D.R.m * Real.log (2 * (D.R.n : ℝ) * D.R.N D.R.m)
      ≤ 2 * D.R.n * L.sc.X' * (4 * L.sc.x) := hB
    _ = 8 * (L.sc.X' * L.sc.x * D.R.n) := by ring
    _ ≤ 10 * (L.sc.X' * L.sc.x * D.R.n) := by linarith
end Formalism.MainNotions.J
