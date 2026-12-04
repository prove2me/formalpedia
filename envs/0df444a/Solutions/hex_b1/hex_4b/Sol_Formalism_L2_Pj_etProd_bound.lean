-- Prove2me | solution 1 for Formalism.L2.Pj.etProd_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:21:18.777149+00:00
-- url     : https://prove2.me/submissions/26456e7f-f2cb-4ba8-a26f-2d3d664ea7a7

import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_67.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtPf
import Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
import Theorems.hex_9a.hex_28.Thm_Formalism_L2_Pj_thRat_nonneg
import Theorems.hex_53.hex_c0.Thm_Formalism_L2_Pj_etKey
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_31.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_I2_T_holds
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_25.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_I2_soPsi_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.soPsi_apply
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.I2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace Formalism.L2.Pj
theorem _root_.solution (X : PT E) {DF : ℕ} (P : ReciprocityTheory.ChartRestriction.G.I2.Par X DF) (r1 : ℕ) (hr1 : 2 ≤ r1)
    (s : (Fin 1 → Vsp X.dim) → ℂ) (hs : s ∈ X.Sec 1 1) (hs0 : s ≠ 0) {i nt Nc : ℕ} {tableLineDegreeTwo : ℝ}
    (c : Fin (2 * r1 ^ 4 * i) → Fin nt → ℤ) (a : Fin (2 * r1 ^ 4 * i) → Fin nt → Fin X.r → Vsp X.dim)
    (hc : ∀ g t, |c g t| ≤ Nc) (ha : ∀ g t, TrOK X r1 (a g t)) (hnum : EtNum E X.r P.q P.m r1 Nc nt tableLineDegreeTwo) :
    ∏ g, ∑ t, |(c g t : ℝ)| * thRat X s (a g t) ≤ Real.exp (-(i : ℝ) * (P.ph - tableLineDegreeTwo)) := by
  obtain ⟨hNc, hnt, hn1, hn2⟩ := hnum
  have e1 : exponentP1 E X.r P.q = P.p1 := rfl
  have e3 : exponentP3 E X.r P.q P.m = P.p3 := rfl
  have ek : etKa0 E P.m = P.ka0 := rfl
  rw [e3, ek] at hn1
  rw [e1] at hn2
  simp only [etB] at hn1
  have hfr := P.hfr
  have hf : 0 < PT.f E := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hfr; omega
  have hr : 0 < X.r := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hfr; omega
  have hd : 0 < dstar (E := E) P.m := by unfold dstar; exact Nat.mul_pos (Nat.mul_pos two_pos hf) P.hm1
  have hrd : 0 < PT.rd E := by linarith [P.hrd]
  have hka : 0 < P.ka0 := by
    unfold ReciprocityTheory.ChartRestriction.G.I2.Par.ka0 RR
    exact mul_pos (mul_pos (by norm_num) (pow_pos hrd 7)) (pow_pos (by exact_mod_cast hd) 2)
  have hr1p : (0 : ℝ) < r1 := by exact_mod_cast (show 0 < r1 by omega)
  have hR : (0 : ℝ) < 2 * (r1 : ℝ) ^ 4 := mul_pos two_pos (pow_pos hr1p 4)
  have hB : 0 < 2 * (r1 : ℝ) ^ 4 * ((X.r * dstar (E := E) P.m : ℝ) / 4) :=
    mul_pos hR (div_pos (mul_pos (by exact_mod_cast hr) (by exact_mod_cast hd)) (by norm_num))
  have hph0 : 0 ≤ P.ph := by
    unfold ReciprocityTheory.ChartRestriction.G.I2.Par.ph PT.ph
    split_ifs <;> positivity
  obtain ⟨bd, hbd⟩ : ∃ bd : ℝ, bd = if 0 < P.ph then Real.exp P.p3 *
      (P.ka0 * P.ph) ^ ((X.r * dstar (E := E) P.m : ℝ) / 4) * Real.exp (-(Real.pi * P.ph / (r1 : ℝ) ^ 4))
      else Real.exp (X.r * P.p1) := ⟨_, rfl⟩
  have hrat : ∀ g t, thRat X s (a g t) ≤ bd := by
    intro g t
    have hT := T_holds E X DF P r1 hr1 (a g t) (ha g t).1 (ha g t).2 s hs hs0
    rw [hbd]
    split_ifs with hp
    · exact hT.1 hp
    · exact hT.2 (le_antisymm (not_lt.1 hp) hph0)
  have hbdpos : 0 < bd := by
    rw [hbd]
    split_ifs with hp
    · exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mul_pos hka hp) _)) (Real.exp_pos _)
    · exact Real.exp_pos _
  have hfac : ∀ g, ∑ t, |(c g t : ℝ)| * thRat X s (a g t) ≤ (nt : ℝ) * Nc * bd := by
    intro g
    calc ∑ t, |(c g t : ℝ)| * thRat X s (a g t) ≤ ∑ _t : Fin nt, (Nc : ℝ) * bd :=
          Finset.sum_le_sum fun t _ => mul_le_mul (by rw [← Int.cast_abs]; exact_mod_cast hc g t) (hrat g t)
            (thRat_nonneg _ _ _) (Nat.cast_nonneg _)
      _ = (nt : ℝ) * Nc * bd := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hNt : (0 : ℝ) < (nt : ℝ) * Nc := mul_pos (Nat.cast_pos.2 hnt) (Nat.cast_pos.2 hNc)
  have hx : 0 < (nt : ℝ) * Nc * bd := mul_pos hNt hbdpos
  have hlog : Real.log ((nt : ℝ) * Nc * bd) ≤ (tableLineDegreeTwo - P.ph) / (2 * (r1 : ℝ) ^ 4) := by
    rw [le_div_iff₀ hR, Real.log_mul hNt.ne' hbdpos.ne']
    by_cases hp : 0 < P.ph
    · have hlb : Real.log bd = P.p3 + (X.r * dstar (E := E) P.m : ℝ) / 4 * Real.log (P.ka0 * P.ph) +
          -(Real.pi * P.ph / (r1 : ℝ) ^ 4) := by
        rw [hbd, if_pos hp, Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mul_pos hka hp) _)).ne'
          (Real.exp_pos _).ne', Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (mul_pos hka hp) _).ne',
          Real.log_exp, Real.log_exp, Real.log_rpow (mul_pos hka hp)]
      rw [hlb]
      have hk := etKey hB hka hp
      have hdiv : Real.pi * P.ph / (r1 : ℝ) ^ 4 * (2 * (r1 : ℝ) ^ 4) = 2 * Real.pi * P.ph := by
        field_simp
      linear_combination hk + hn1 - hdiv
    · have hp0 : P.ph = 0 := le_antisymm (not_lt.1 hp) hph0
      have hlb : Real.log bd = X.r * P.p1 := by rw [hbd, if_neg hp, Real.log_exp]
      rw [hlb]
      linear_combination hn2 + hp0
  calc ∏ g, ∑ t, |(c g t : ℝ)| * thRat X s (a g t) ≤ ∏ _g : Fin (2 * r1 ^ 4 * i), ((nt : ℝ) * Nc * bd) :=
        Finset.prod_le_prod (fun g _ => Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (thRat_nonneg _ _ _))
          (fun g _ => hfac g)
    _ = ((nt : ℝ) * Nc * bd) ^ (2 * r1 ^ 4 * i) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Real.exp (((2 * r1 ^ 4 * i : ℕ) : ℝ) * Real.log ((nt : ℝ) * Nc * bd)) := by
        rw [Real.exp_nat_mul, Real.exp_log hx]
    _ ≤ Real.exp (((2 * r1 ^ 4 * i : ℕ) : ℝ) * ((tableLineDegreeTwo - P.ph) / (2 * (r1 : ℝ) ^ 4))) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    _ = Real.exp (-(i : ℝ) * (P.ph - tableLineDegreeTwo)) := by
        congr 1
        have hr1ne : (r1 : ℝ) ≠ 0 := hr1p.ne'
        push_cast
        field_simp
        ring
end Formalism.L2.Pj
