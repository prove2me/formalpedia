-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.sizeDataAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:13:12.643663+00:00
-- url     : https://prove2.me/submissions/7b26eae7-2da0-420f-87dd-549a1330c6f5

import Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
import Theorems.hex_23.hex_4d.Thm_P2M_Formalism_MainNotions_Inhab_scale_w___bounds_a4ce47a70cd4
import Theorems.hex_22.hex_03.Thm_Formalism_MainNotions_Inhab_exists_odd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_fc.Thm_Formalism_HC_cyclicFrame_index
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution : SizeDataAt := by
  intro eps he0 he1
  have hx1 : (1 : ℝ) < (30 : ℝ) ^ (1 / eps) := Real.one_lt_rpow (by norm_num) (by positivity)
  refine ⟨(30 : ℝ) ^ (1 / eps), hx1, fun x hx => ?_⟩
  have hx0 : 1 < x := hx1.trans hx
  have hL : 30 < x ^ eps := by
    have h1 : ((30 : ℝ) ^ (1 / eps)) ^ eps < x ^ eps := Real.rpow_lt_rpow (by positivity) hx he0
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel he0.ne', Real.rpow_one] at h1
  obtain ⟨s, hs1, hs2⟩ := exists_odd (x ^ eps - 2) (by linarith)
  set sc : Scale := ⟨x, eps, hx0, he0, he1, 1, le_rfl⟩ with hsc
  have hscL : sc.L = x ^ eps := rfl
  have hscb : sc.b = Real.exp (x ^ eps) := rfl
  have hb0 : 0 < sc.b := Real.exp_pos _
  have hbL : x ^ eps + 1 ≤ sc.b := Real.add_one_le_exp _
  have hβ1 : sc.b ≤ (⌈sc.b⌉₊ : ℝ) := Nat.le_ceil _
  have hβ2 : (⌈sc.b⌉₊ : ℝ) < sc.b + 1 := Nat.ceil_lt_add_one hb0.le
  have hs2' : 2 * (s : ℝ) + 15 < x ^ eps + 2 := by push_cast at hs2; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hbsq : 21 * sc.b ≤ sc.b ^ 2 := by nlinarith
  refine ⟨s, ⌊x ^ (eps / 5)⌋₊,
    10 * ⌈Real.logb 5 (((Rt s).n : ℝ) * (Rt s).N (Rt s).m / (Rt s).m)⌉₊ + 20, ⌈sc.b⌉₊,
    Real.exp (256 * x ^ eps), ?_, ?_, ?_⟩
  · exact Nat.one_le_ceil_iff.2 hb0
  · exact Real.one_lt_exp_iff.2 (by linarith)
  intro lb D A u0 T Tstar hT hF
  have hR : D.R = Rt s := congrArg Sigma.fst hF.host_eq
  have hTT : D.host.TT = ∅ :=
    (congrArg (fun p : Σ R : Ranks, Host R => p.2.TT = ∅) hF.host_eq).mpr rfl
  have hLw : D.host.Lw = _ := congrArg (fun p : Σ R : Ranks, Host R => p.2.Lw) hF.host_eq
  have hsb : D.host.splitBound = _ := congrArg (fun p : Σ R : Ranks, Host R => p.2.splitBound) hF.host_eq
  have hQS : D.host.QS = 16 := congrArg (fun p : Σ R : Ranks, Host R => p.2.QS) hF.host_eq
  have hone : (1 : ℝ) ≤ sc.x ^ (sc.eps / 100) := Real.one_le_rpow hx0.le (by positivity)
  have hk : D.R.k = 8 := by rw [hR]; rfl
  have hm : D.R.m = 2 := by rw [hR]; rfl
  have hn : D.R.n = 4 := by rw [hR]; rfl
  have hf : D.R.f = 8 := by rw [hR]; rfl
  have ht : D.R.t = 2 * s + 15 := by rw [hR]; rfl
  have hSc : (D.R.k : ℝ) * (4 * (D.s.Del : ℝ)) = 32 := by rw [hk, hF.Del_eq]; norm_num
  have hw := scale_w''_bounds sc D.R.n (by omega)
  have hwj : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, sc.b ≤ wj D j τ ∧ wj D j τ ≤ sc.b + 1 + 3 * ((s : ℝ) + 9) := by
    intro j h1 h2 τ
    have h : j - 1 < D.R.m := by omega
    unfold wj
    rw [dif_pos h, hF.he]
    obtain h3 | h3 : j - 1 = 0 ∨ j - 1 = 1 := by omega
    all_goals
      simp only [h3]
      push_cast
      constructor <;> linarith
  refine ⟨sizeDataOfAjZero D sc hTT hF.Aj_eq ?_ ?_ ?_ ?_ ?_ ⌈Real.logb 5 (((Rt s).n : ℝ) * (Rt s).N (Rt s).m / (Rt s).m)⌉₊ ?_ ?_
    (2 * sc.b + 4 * ((s : ℝ) + 9) + 2) 2 (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hSc]; norm_num)
    eps ?_ 1 one_pos ?_ (x ^ eps) (congrArg (fun p : Σ R : Ranks, Host R => p.2.T2.card) hF.host_eq), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro u
    rw [hm, hF.T_eq]
    norm_num
    exact hT
  · intro τ j
    rw [hF.hb]
    obtain h3 | h3 : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    all_goals
      rw [h3]
      push_cast
      linarith
  · rw [hsb]
    show ⌊x ^ (eps / 1 / 5)⌋₊ ≤ ⌊x ^ (eps / 5)⌋₊
    rw [div_one]
  · have h1 : D.R.o = 1 := by rw [hR]; exact Formalism.HC.cyclicFrame_index 2
    rw [h1, Nat.cast_one]
    exact hone
  · rw [hQS, hn]
    push_cast
    linarith
  · rw [hR]; exact Nat.le_ceil _
  · rw [hLw]; show _ ≤ _ + 20 + 4; omega
  · intro j h1 h2 τ _
    obtain ⟨a1, a2⟩ := hwj j h1 h2 τ
    constructor <;> linarith
  · intro j h1 h2 τ _
    obtain ⟨a1, a2⟩ := hwj j h1 h2 τ
    constructor <;> linarith [hw.1, hw.2]
  · intro τ h0 _
    rw [hSc, hF.hu0, hF.hv]
    norm_num
  · intro τ i
    rw [hSc, hF.hv]
    have h3 : ((i : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : (i : ℕ) ≤ 6)
    have h4 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := by positivity
    push_cast
    constructor <;> linarith
  · intro u τ i h1 h2
    rw [hSc, hF.hu u τ i h1 h2]
    have h3 : ((i : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : (i : ℕ) ≤ 6)
    have h4 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast
    constructor <;> linarith
  · intro τ i j
    rw [hF.hb, hF.he]
    obtain h3 | h3 : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    all_goals
      obtain h4 | h4 : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
      all_goals
        rw [h3, h4]
        push_cast
        rw [abs_le]
        constructor <;> linarith
  · rw [ht]
    show 1 ≤ _ ∧ _ ≤ x ^ eps
    push_cast at hs1 hs2 ⊢
    constructor <;> linarith
  · intro u
    rw [hF.Gam_eq, Real.log_exp, hm, hf, hscL]
    norm_num
end Formalism.MainNotions.Inhab
