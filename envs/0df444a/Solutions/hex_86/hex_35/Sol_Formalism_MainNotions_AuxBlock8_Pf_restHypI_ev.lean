-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.restHypI_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:13:10.117231+00:00
-- url     : https://prove2.me/submissions/da086afa-a4c6-4b44-b9a9-e2823761c227

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_c8.hex_f9.Thm_Formalism_MainNotions_AuxBlock8_Pf_ev_log
import Theorems.hex_69.hex_cc.Thm_Formalism_MainNotions_AuxBlock8_Pf_ev_pow
import Theorems.hex_4e.hex_de.Thm_Formalism_MainNotions_AuxBlock8_Pf_cGE_nonneg
import Theorems.hex_cf.hex_f6.Thm_Formalism_MainNotions_AuxBlock8_Pf_one_le_xpow
import Theorems.hex_57.hex_56.Thm_Formalism_MainNotions_AuxBlock8_Pf_first_count_le_log
import Theorems.hex_08.hex_ea.Thm_Formalism_MainNotions_AuxBlock8_Pf_k_le_x_pow_six
import Theorems.hex_de.hex_85.Thm_Formalism_MainNotions_AuxBlock8_Pf_one_le_k
import Theorems.hex_96.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_xpow_le_exp
import Theorems.hex_18.hex_2f.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_big_le_b__4c2bc2ff976a
import Theorems.hex_42.hex_ed.Thm_Formalism_MainNotions_AuxBlock8_Pf_parameter_product_le_arith
import Theorems.hex_8e.hex_e8.Thm_Formalism_MainNotions_AuxBlock8_Pf_DI_arith
import Theorems.hex_7a.hex_fa.Thm_Formalism_MainNotions_AuxBlock8_Pf_height_bound_product_arith
import Theorems.hex_b6.hex_27.Thm_Formalism_MainNotions_AuxBlock8_Pf_ord_le_n
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_22.hex_73.Thm_Formalism_MainNotions_AuxBlock8_Pf_Nv_eq
import Theorems.hex_09.hex_c6.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_goodReps
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
set_option maxHeartbeats 2000000
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (eps : ℝ) (K : Consts) (hK : K.Nonneg) (Cm C31 : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L), L.sc.x = x → L.sc.eps = eps → TypePrimeSizeConds D L K →
      adm5 D L K (eps / 48) → ArchimedeanSignatureMatching D L K → adm1 D L X C31 → NumMean D L K Cm → RestHypI X K := by
  by_cases he : 0 < eps ∧ eps < 1 / 52
  swap
  · refine Filter.Eventually.of_forall fun x D L _ _ h2 => ?_
    exact absurd ⟨h2 ▸ L.sc.eps_pos, h2 ▸ L.sc.eps_lt⟩ he
  obtain ⟨he0, he1⟩ := he
  have F1 := ev_pow 7 (-2) 0 (by norm_num)
  have F2 := ev_log (2 * cNE eps + 3) 1 one_pos
  have F3 := ev_log 128 (eps - eps / 48) (by linarith)
  have F4 := ev_pow (20 * K.kI) 0 eps he0
  have F5 := ev_log 39 (eps / 3) (by positivity)
  have F6 := ev_pow K.kI 4 (9 / 2) (by norm_num)
  have F7 := ev_log 340 eps he0
  have F8 := ev_pow 16 (11 * eps / 24 + eps / 48) eps (by linarith)
  have F9 := ev_pow 2 (eps / 4) eps (by linarith)
  have WorkedExample := ev_pow 4 (eps / 3) eps (by linarith)
  filter_upwards [F1, F2, F3, F4, F5, F6, F7, F8, F9, WorkedExample, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop 7,
    eventually_ge_atTop (320 * K.DI + 1), eventually_ge_atTop K.kI] with
    x f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 hxe hx7 hxDI hxkI D L X hx heps hSz h5 h4 h1 NM
  clear F1 F2 F3 F4 F5 F6 F7 F8 F9 WorkedExample
  subst hx
  subst heps
  intro p hc hp0 t0 ht0
  obtain ⟨hS, hSc, _⟩ := hSz
  have hx0 := sc_x_pos L.sc
  have hx1 := L.sc.one_lt_alt
  have lx1 : 1 ≤ Real.log L.sc.x := (Real.le_log_iff_exp_le hx0).2 hxe
  have hk1 := one_le_k D
  have hk6r := k_le_x_pow_six L hS
  have hk6 : (D.R.k : ℝ) ≤ L.sc.x ^ 6 := by
    rwa [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hk6r
  have hA13 : L.sc.x ^ (Scale.A / 2) = L.sc.x ^ 13 := by
    rw [show Scale.A / 2 = ((13 : ℕ) : ℝ) by unfold Scale.A; norm_num, Real.rpow_natCast]
  have hA26 : L.sc.x ^ Scale.A = L.sc.x ^ 26 := by
    rw [show Scale.A = ((26 : ℕ) : ℝ) by unfold Scale.A; norm_num, Real.rpow_natCast]
  have hd1 : L.sc.delta1 ≤ 1 := by
    unfold Scale.delta1
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
  have hd0 := sc_delta1_pos L.sc
  obtain ⟨hSN, -, hSK, -, -, -, -, -, -, -, -, -, -, -, -, -, hSDel, -⟩ := hS
  unfold Formalism.MainNotions.SizeN Formalism.MainNotions.szTh at hSN
  unfold Formalism.MainNotions.SizeK Formalism.MainNotions.szTh at hSK
  have hklo : L.sc.x ^ (9 / 2 : ℝ) ≤ (D.R.k : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) hSK.1
  have hn3 : (D.R.n : ℝ) ≤ L.sc.x ^ 3 := by
    have := le_trans hSN.2 (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : 2 + 8 * L.sc.eps + L.sc.eps / 100 ≤ (3 : ℝ)))
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  obtain ⟨hr, hg⟩ := mem_goodReps ht0
  have hord3 : 3 * Formalism.MainNotions.G.Gp L.sc ≤ addOrderOf (hP D p) := by
    have := le_trans NM.Gp hc.2.2.2.1
    exact_mod_cast this
  have hN40 := ((h1 p hc.1 hc.2.2.1 hc.2.2.2.1 NM.second_level_lt_good_bound hord3 t0 hr hg).1).2
  rw [Nv_eq X p hc.2.2.1 t0 hr] at hN40
  have hn'n : (addOrderOf (hP D p) : ℝ) ≤ (D.R.n : ℝ) := by
    exact_mod_cast ord_le_n D (hP D p)
  have hNn' : ((topsPos D p t0).card : ℝ) ≤ (addOrderOf (hP D p) : ℝ) := by
    have := Finset.card_le_univ (topsPos D p t0)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  generalize (topsPos D p t0).card = N at *
  generalize addOrderOf (hP D p) = n' at *
  have hn'3 : (n' : ℝ) ≤ L.sc.x ^ 3 := le_trans hn'n hn3
  have hN3 : (N : ℝ) ≤ L.sc.x ^ 3 := le_trans hNn' hn'3
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hn'0 : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg _
  obtain ⟨hLalo, hLahi, hQ⟩ := h5
  have hLa1 : 1 ≤ La K L.sc := le_trans (one_le_xpow L.sc _ (by linarith)) hLalo
  have hLax : La K L.sc ≤ L.sc.x := by
    refine le_trans hLahi ?_
    have := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : L.sc.eps + L.sc.eps / 48 ≤ (1 : ℝ))
    rwa [Real.rpow_one] at this
  have hxex : L.sc.x ^ L.sc.eps ≤ L.sc.x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : L.sc.eps ≤ (1 : ℝ))
    rwa [Real.rpow_one] at this
  have hxe1 : 1 ≤ L.sc.x ^ L.sc.eps := one_le_xpow L.sc _ he0.le
  have hN1x : (N1 L.sc : ℝ) ≤ L.sc.x := by
    have h := first_count_le_log L.sc hxe
    have hc0 : 0 ≤ cNE L.sc.eps := by have := cGE_nonneg L.sc.eps he0; unfold cNE; positivity
    rw [Real.rpow_one] at f2
    nlinarith
  have hloga : Real.log L.sc.a = Real.log L.sc.x + L.sc.x ^ L.sc.eps := by
    unfold Scale.a Scale.b Scale.L
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlx : Real.log L.sc.x ≤ L.sc.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hloga2 : Real.log L.sc.a ≤ 2 * L.sc.x := by rw [hloga]; linarith
  have hloga0 : 0 ≤ Real.log L.sc.a := by rw [hloga]; linarith
  have hb0 := sc_b'_nonneg L.sc
  have ha0 : 0 < L.sc.a := lt_trans one_pos (sc_one_lt_a L.sc)
  have hX'0 : 0 < L.sc.X' := by unfold Scale.X'; exact Real.exp_pos _
  have hk0 : (0 : ℝ) < (D.R.k : ℝ) := by linarith
  have hrho := h4.1
  have hx2 : L.sc.x ^ (-2 : ℝ) ≤ 1 / 7 := by
    rw [Real.rpow_zero] at f1; linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hc.1.two_le
  have hrho7 : rho D K L.sc ≤ 1 / 7 := le_trans hrho hx2
  have hrho1 : 4 * Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc / D.R.k ≤ 1 / 7 := by
    have h0 : 0 ≤ K.rho * (N1 L.sc : ℝ) * La K L.sc / D.R.k := by
      have : 0 ≤ K.rho := hK.2.1
      positivity
    have h7 := hrho7
    unfold rho at h7
    linarith only [h0, h7]
  have hkI0 : 0 ≤ K.kI := hK.2.2.2.2.2.2.2.2.2.2.1
  have hDI0 : 0 ≤ K.DI := hK.2.2.2.2.2.2.2.1
  unfold HypI
  dsimp only
  rw [hA13]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hN40, ?_⟩
  ·
    have : (D.R.k : ℝ) ^ 2 * (L.sc.x ^ 13) ^ 2 = L.sc.p0 D.R.k := by
      unfold Scale.p0; rw [hA26]; ring
    rw [this]; exact hp0
  ·
    have : L.sc.a / L.sc.b' = L.sc.X' := by
      unfold Scale.b'; field_simp
    rw [this]; exact hc.2.1
  · linarith only [hrho7]
  ·
    have h : 2 * (N1 L.sc : ℝ) + 3 ≤ (D.R.k : ℝ) := by
      have h := first_count_le_log L.sc hxe
      rw [Real.rpow_one] at f2
      have hxk : L.sc.x ≤ (D.R.k : ℝ) := by
        refine le_trans ?_ hklo
        have := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1 : ℝ) ≤ 9 / 2)
        rwa [Real.rpow_one] at this
      linarith only [h, f2, hxk, lx1]
    have h' : 2 * N1 L.sc + 3 ≤ D.R.k := by exact_mod_cast h
    omega
  ·
    rcases eq_or_lt_of_le hN0 with h0 | h0
    · rw [← h0]; simp; linarith
    · have hpos : 0 < (N : ℝ) * L.sc.x ^ 13 := by positivity
      have hle : (N : ℝ) * L.sc.x ^ 13 ≤ L.sc.x ^ 16 := by
        calc (N : ℝ) * L.sc.x ^ 13 ≤ L.sc.x ^ 3 * L.sc.x ^ 13 := by gcongr
          _ = L.sc.x ^ 16 := by ring
      have := Real.log_le_log hpos hle
      rw [Real.log_pow] at this
      push_cast at this
      linarith
  ·
    have h : L.sc.x ^ L.sc.eps / 20 * (N : ℝ) ≤ Nstar D L.sc * L.sc.x ^ L.sc.eps := by
      unfold Nstar
      have : (N : ℝ) ≤ 40 * (D.R.n : ℝ) * L.sc.delta1 := by
        refine le_trans hN40 ?_
        have := mul_le_mul_of_nonneg_right hn'n hd0.le
        nlinarith
      nlinarith
    have h2 : 0 ≤ La K L.sc * L.sc.b' / D.R.k := by positivity
    calc L.sc.x ^ L.sc.eps / 20 * (N : ℝ) * La K L.sc * L.sc.b' / D.R.k
        = (L.sc.x ^ L.sc.eps / 20 * (N : ℝ)) * (La K L.sc * L.sc.b' / D.R.k) := by ring
      _ ≤ (Nstar D L.sc * L.sc.x ^ L.sc.eps) * (La K L.sc * L.sc.b' / D.R.k) := mul_le_mul_of_nonneg_right h h2
      _ = _ := by ring
  ·
    have : 2 * (Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc * L.sc.b' / D.R.k) =
        (4 * Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc / D.R.k) * (L.sc.b' / 2) := by ring
    rw [this]
    nlinarith
  ·
    rw [Real.rpow_zero] at f4; linarith
  ·
    apply parameter_product_le_arith L.sc.x _ _ _ _ _ _ _ (by linarith) hk0.le (by positivity) hN0 (by linarith) hloga0 hk6 (by ring)
      (by linarith) hN3 hLax hloga2
    have := xpow_le_exp L.sc.x 39 _ hx0 f5
    rwa [show (39 : ℝ) = ((39 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  ·
    have hLa2 : La K L.sc ^ 2 ≤ L.sc.x := by
      have h1 : La K L.sc ^ 2 ≤ (L.sc.x ^ (L.sc.eps + L.sc.eps / 48)) ^ 2 := by gcongr
      have h2 : (L.sc.x ^ (L.sc.eps + L.sc.eps / 48)) ^ 2 = L.sc.x ^ ((L.sc.eps + L.sc.eps / 48) * 2) := by
        rw [Real.rpow_mul hx0.le]; norm_cast
      have h3 := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : (L.sc.eps + L.sc.eps / 48) * 2 ≤ (1 : ℝ))
      rw [Real.rpow_one] at h3
      linarith
    have h4' : L.sc.x ^ (4 : ℝ) = L.sc.x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4'] at f6
    calc K.kI * (N : ℝ) * La K L.sc ^ 2 ≤ K.kI * L.sc.x ^ 3 * L.sc.x := by gcongr
      _ = K.kI * L.sc.x ^ 4 := by ring
      _ ≤ _ := le_trans f6 hklo
  ·
    have h1 : L.sc.x ^ L.sc.eps * La K L.sc ≤ L.sc.x := by
      calc L.sc.x ^ L.sc.eps * La K L.sc ≤ L.sc.x ^ L.sc.eps * L.sc.x ^ (L.sc.eps + L.sc.eps / 48) := by gcongr
        _ = L.sc.x ^ (L.sc.eps + (L.sc.eps + L.sc.eps / 48)) := by rw [← Real.rpow_add hx0]
        _ ≤ L.sc.x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        _ = L.sc.x := Real.rpow_one _
    have h2 : L.sc.x ^ 4 ≤ (D.R.k : ℝ) := by
      refine le_trans ?_ hklo
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    have h3 : (L.sc.x ^ L.sc.eps * La K L.sc) * (N : ℝ) ≤ L.sc.x * L.sc.x ^ 3 := by gcongr
    have h4 : 0 < L.sc.x ^ 4 := by positivity
    have h5 : 2 * (L.sc.x ^ L.sc.eps / 20) * (N : ℝ) * La K L.sc = (L.sc.x ^ L.sc.eps * La K L.sc) * (N : ℝ) / 10 := by ring
    rw [h5]
    have h6 : L.sc.x * L.sc.x ^ 3 = L.sc.x ^ 4 := by ring
    linarith
  · exact hSc
  ·
    have hΔ : 0 < (D.s.Del : ℝ) := by
      have h := L.Sc_pos
      rw [L.Sc_eq] at h
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have hΔE : (D.s.Del : ℝ) ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4) / 2) := by
      rw [← Real.exp_log hΔ]
      exact Real.exp_le_exp.2 hSDel.2.2.1
    have hQ0 : 0 < Qp L.sc p := by unfold Qp; positivity
    have hQE : Qp L.sc p ≤ Real.exp (L.sc.x ^ (11 * L.sc.eps / 24 + L.sc.eps / 48)) := by
      rw [← Real.exp_log hQ0]
      exact Real.exp_le_exp.2 ((hQ p hc.1).2 hc.2.1)
    have hlb0 : 0 ≤ Real.logb p L.sc.a := Real.logb_nonneg (by linarith) (sc_one_lt_a L.sc).le
    have hlb : Real.logb p L.sc.a ≤ 4 * L.sc.x := by
      unfold Real.logb
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hlp : (1 / 2 : ℝ) ≤ Real.log p := le_trans hl2 (Real.log_le_log (by norm_num) hp2)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hNp0 : 0 ≤ NplusF L.sc n' := by unfold NplusF; positivity
    have hNp : NplusF L.sc n' ≤ 40 * L.sc.x ^ 3 := by
      unfold NplusF
      have := mul_le_mul hn'3 hd1 hd0.le (by positivity)
      nlinarith
    have hDIf : ((DIf K L p n' : ℕ) : ℝ) ≤ L.sc.x ^ 49 := by
      unfold DIf
      rw [hA13]
      have hW0 : 0 ≤ K.DI * NplusF L.sc n' * (L.sc.x ^ 13) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) *
          Real.logb p L.sc.a := by positivity
      have h1 := Nat.ceil_lt_add_one hW0
      have h2 := DI_arith L.sc.x K.DI (NplusF L.sc n') ((L.sc.x ^ 13) ^ 2) (N1 L.sc : ℝ) (D.R.k : ℝ)
        (Real.logb p L.sc.a) hx1.le hDI0 hNp0 (Nat.cast_nonneg _) hk0.le hlb0 hxDI hNp (by ring) hN1x hk6 hlb
      linarith
    have hcG : cG L ≤ 16 * L.sc.x ^ 6 * Real.exp (L.sc.x ^ (L.sc.eps / 4) / 2) := by
      unfold cG
      rw [L.Sc_eq]
      have := mul_le_mul hk6 hΔE hΔ.le (by positivity)
      nlinarith
    have hcG0 : 0 ≤ cG L := by unfold cG; have := L.Sc_pos; linarith
    apply height_bound_product_arith L.sc.x K.kI _ _ _ _ _ _ _ (Real.exp (L.sc.x ^ (L.sc.eps / 4) / 2))
      (Real.exp (L.sc.x ^ (11 * L.sc.eps / 24 + L.sc.eps / 48)) ^ 4) _ hx7 hkI0 hk0.le hN0 hn'0 (by positivity)
      (Nat.cast_nonneg _) hcG0 (Real.one_le_exp (by positivity)) hxkI hk6 hN3 hn'3 (by gcongr) hDIf hcG rfl
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply big_le_b' L.sc 85
    push_cast
    linarith
end Formalism.MainNotions.AuxBlock8.Pf
