-- Prove2me | solution 1 for GlobalTheory.EX.levelPrime_of_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:45:34.300747+00:00
-- url     : https://prove2.me/submissions/9f3e4bdd-084b-4d73-a797-7fa2ab6a1036

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLowerStatement
import Definitions.hex_8e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesDyadicLowerBound
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeNormOneShortInterval
import Definitions.hex_8a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrime
import Theorems.hex_67.hex_72.Thm_GlobalTheory_EX_normOne_of_pair
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_cf.hex_a3.Thm_GlobalTheory_EX_rank_basic_bounds
import Theorems.hex_93.hex_11.Thm_GlobalTheory_EX_rank_mul_le
import Theorems.hex_a3.hex_50.Thm_GlobalTheory_Mem_An_ShortWindow_ev_log_le
import Theorems.hex_b3.hex_11.Thm_GlobalTheory_Mem_An_ShortWindow_exp_term_le
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_50.hex_52.Thm_GlobalTheory_T_norm_primes_short_interval_lower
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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


section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
namespace GlobalTheory.EX
open Filter Topology GlobalTheory.Mem.An.ShortWindow in

private theorem exists_prime_normOne_mod (hTZ : GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates) (eps : ℝ) (he : 0 < eps) (cs CY : ℝ) (hcs : 0 < cs)
    (hCY : 0 < CY) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ N d g₁ g₂ m : ℕ, d.Prime → d % 4 = 3 → 100 ≤ d → 0 < N → d ∣ N →
      Real.log N ≤ 3 * x ^ (eps / 5) * Real.log x ^ 2 → 1 ≤ g₁ → 1 ≤ g₂ → Real.log g₁ ≤ CY * x ^ eps →
      Real.log g₂ ≤ CY * x ^ eps → x ^ ((1 : ℝ) / 3) ≤ m → ∀ W Ts : ℝ, 1 ≤ W → W ≤ x ^ (12 : ℝ) → 0 < Ts →
      cs * m * x ^ eps ≤ Real.log Ts →
      ∃ T : ℕ, T.Prime ∧ Ts < T ∧ (T : ℝ) ≤ (1 + 1 / W) * Ts ∧ GlobalTheory.Mem.An.NormOne d (N * (g₁ * g₂) ^ 2) T := by
  obtain ⟨C₀, Cr, cr, c, hC₀, hCr, hcr, hc, H⟩ := GlobalTheory.T.norm_primes_short_interval_lower hTZ
  set CB : ℝ := 8 * CY + 12 with hCB
  have hCB0 : 0 < CB := by positivity
  have e1 := ev_log_le (a := 2 * eps / 5) (k := 1) (by positivity) one_pos 0 1 one_pos
  have e2 := ev_log_le (a := 1 / 3) (k := cs) (by positivity) hcs (C₀ * CB) 1 one_pos
  have e3 := ev_log_le (a := 1 / 3) (k := cr * cs / CB) (by positivity) (by positivity) (Real.log (200 * Cr)) 12 (by norm_num)
  have e4 := ev_log_le (a := 1 / 6) (k := cr * Real.sqrt cs) (by positivity) (by positivity) (Real.log (200 * Cr)) 12 (by norm_num)
  have e5 := ev_log_le (a := 1 / 3) (k := cs / 3) (by positivity) (by positivity) (7 * CB) 12 (by norm_num)
  have e6 := Real.tendsto_log_atTop.eventually_ge_atTop (100 : ℝ)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (eventually_ge_atTop (1 : ℝ))))))))
  refine ⟨x₀, fun x hx N d g₁ g₂ m hd hd4 hd100 hN0 hdN hN hg₁ hg₂ hl₁ hl₂ hm W Ts hW hWx hTs hT => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, hx1⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hW0 : 0 < W := by linarith
  set L : ℝ := x ^ eps with hL
  set u : ℝ := x ^ ((1 : ℝ) / 3) with hu
  have hL1 : 1 ≤ L := Real.one_le_rpow hx1 he.le
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1 (by norm_num)
  have hlx : 0 ≤ Real.log x := by linarith
  have hd1 : 1 ≤ d := hd.one_lt.le
  set M : ℕ := N * (g₁ * g₂) ^ 2 with hM
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (by positivity)
  set B : ℝ := 4 * (d : ℝ) * (M : ℝ) ^ 2 with hB
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hdNR : (d : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN0 hdN
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hg₁R : (1 : ℝ) ≤ g₁ := by exact_mod_cast hg₁
  have hg₂R : (1 : ℝ) ≤ g₂ := by exact_mod_cast hg₂
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hB1 : 1 < B := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hMR
    calc (1 : ℝ) < 4 * 1 * 1 := by norm_num
      _ ≤ 4 * (d : ℝ) * (M : ℝ) ^ 2 := by gcongr
  have hB0 : 0 < B := by linarith
  have hlB0 : 0 < Real.log B := Real.log_pos hB1
  have hNL : Real.log N ≤ 3 * L := by
    have h1 : Real.log x ^ 2 ≤ (x ^ (2 * eps / 5)) ^ 2 := by
      gcongr; linarith
    have h2 : x ^ (eps / 5) * (x ^ (2 * eps / 5)) ^ 2 = L := by
      rw [hL, sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
    have h3 : 0 ≤ x ^ (eps / 5) := by positivity
    calc _ ≤ 3 * x ^ (eps / 5) * Real.log x ^ 2 := hN
      _ ≤ 3 * x ^ (eps / 5) * (x ^ (2 * eps / 5)) ^ 2 := by gcongr
      _ = 3 * L := by rw [mul_assoc, h2]
  have hlB : Real.log B ≤ CB * L := by
    have h1 : B ≤ 4 * (N : ℝ) ^ 3 * (g₁ : ℝ) ^ 4 * (g₂ : ℝ) ^ 4 := by
      calc B = (4 * d : ℝ) * ((N : ℝ) ^ 2 * (g₁ : ℝ) ^ 4 * (g₂ : ℝ) ^ 4) := by
            rw [hB, hM]; push_cast; ring
        _ ≤ (4 * N : ℝ) * ((N : ℝ) ^ 2 * (g₁ : ℝ) ^ 4 * (g₂ : ℝ) ^ 4) := by gcongr
        _ = _ := by ring
    have h2 := Real.log_le_log hB0 h1
    generalize Real.log B = lB at h2 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h2
    push_cast at h2
    have b3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [hCB]; linarith
  have hT' : cs * u * L ≤ Real.log Ts := le_trans (by gcongr) hT
  have hT0 : 0 < Real.log Ts := lt_of_lt_of_le (by positivity) hT'
  have a1 : B ^ C₀ ≤ Ts := by
    rw [Real.rpow_def_of_pos hB0, ← Real.le_log_iff_exp_le hTs]
    calc Real.log B * C₀ ≤ CB * L * C₀ := by gcongr
      _ = (C₀ * CB) * L := by ring
      _ ≤ cs * u * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := hT'
  have a2 : 1 / W ≤ 1 := by rw [div_le_one hW0]; exact hW
  have a3 : Formalism.HermitianLattices.GL2PrimeSums.rhoErr Cr cr B Ts ≤ 1 / W / 100 := by
    unfold Formalism.HermitianLattices.GL2PrimeSums.rhoErr
    have b1 : Cr * Real.exp (-(cr * Real.log Ts / Real.log B)) ≤ 1 / W / 200 := by
      refine exp_term_le hCr hx0 hW hWx (e3.trans ?_)
      rw [le_div_iff₀ hlB0]
      calc cr * cs / CB * u * Real.log B ≤ cr * cs / CB * u * (CB * L) := by gcongr
        _ = cr * (cs * u * L) := by field_simp
        _ ≤ _ := by gcongr
    have b2 : Cr * Real.exp (-(cr * Real.sqrt (Real.log Ts))) ≤ 1 / W / 200 := by
      refine exp_term_le hCr hx0 hW hWx (e4.trans ?_)
      rw [mul_assoc]
      gcongr
      apply Real.le_sqrt_of_sq_le
      have : (x ^ ((1 : ℝ) / 6)) ^ 2 = u := by
        rw [hu, sq, ← Real.rpow_add hx0]; congr 1; norm_num
      rw [mul_pow, Real.sq_sqrt hcs.le, this]
      refine le_trans ?_ hT'
      exact le_mul_of_one_le_right (by positivity) hL1
    rw [neg_mul, neg_mul, neg_div]
    linarith
  have a4 : B ^ (7 : ℝ) ≤ 1 / W * Ts ^ ((1 : ℝ) / 3) := by
    have b1 : Real.log B * 7 + Real.log x * 12 ≤ Real.log Ts * (1 / 3) := by
      have c1 : Real.log x * 12 ≤ Real.log x * 12 * L := le_mul_of_one_le_right (by positivity) hL1
      have c2 : (7 * CB + 12 * Real.log x) * L ≤ cs / 3 * u * L := by gcongr
      linarith only [c1, c2, hlB, hT']
    have b2 := Real.exp_le_exp.2 b1
    rw [Real.exp_add, ← Real.rpow_def_of_pos hB0, ← Real.rpow_def_of_pos hx0, ← Real.rpow_def_of_pos hTs] at b2
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hW0]
    refine le_trans ?_ b2
    gcongr
  have key := H d M hd hd4 hd100 hM1 Ts (1 / W) a1 a2 a3 a4
  have hpos : (0 : ℝ) < ((GlobalTheory.Mem.An.normPrimes d M Ts (Ts * (1 + 1 / W))).card : ℝ) :=
    lt_of_lt_of_le (by positivity) key
  obtain ⟨T, hTm⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  unfold GlobalTheory.Mem.An.normPrimes at hTm
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hTm
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := hTm
  refine ⟨T, t3, Nat.lt_of_floor_lt t1, ?_, t4⟩
  rw [mul_comm]
  exact (Nat.le_floor_iff (by positivity)).1 t2
end GlobalTheory.EX
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution (hT : GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates) : LevelPrime := by
  intro eps c he0 he1 hc
  obtain ⟨x0, hx0⟩ := exists_prime_normOne_mod hT eps he0 c 9 hc (by norm_num)
  obtain ⟨x1, hx1⟩ := rank_basic_bounds eps he0 he1
  refine ⟨max x0 x1, fun s R N d g0 g1 Ts hs hx hR hq hg0 hg1 hb0 hb1 hTs hlog => ?_⟩
  obtain ⟨hd, hd4, hd100, hN0, hdN, hN⟩ := hq
  obtain ⟨hf, -, hr, hkr, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ :=
    hx1 s R hs (le_trans (le_max_right _ _) hx) hR
  have hx1' := s.one_lt_alt
  have hxp : 0 < s.x := by linarith
  have hn : 1 ≤ R.n := Formalism.HC.Frame.ord_pos _
  have hk : (1 : ℝ) ≤ R.k := by
    have := R.m_add_three_le_k
    exact_mod_cast (by omega : 1 ≤ R.k)
  have hf1 : (1 : ℝ) ≤ R.f := by
    exact_mod_cast (by unfold Ranks.f; omega : 1 ≤ R.f)
  have hL : s.L = s.x ^ eps := by rw [← hs]; rfl
  have hg : ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ s.b ^ 9 → Real.log g ≤ 9 * s.x ^ eps := by
    intro g h1 h2
    have h3 : (0 : ℝ) < g := by exact_mod_cast h1
    refine (Real.log_le_log h3 h2).trans (le_of_eq ?_)
    rw [Real.log_pow, Scale.b, Real.log_exp, hL]
    norm_num
  have hm' : s.x ^ ((1 : ℝ) / 3) ≤ (R.m : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1'.le (by rw [hs]; linarith)).trans hm
  have hW1 : (1 : ℝ) ≤ (R.f : ℝ) * R.k := one_le_mul_of_one_le_of_one_le hf1 hk
  have hW2 : (R.f : ℝ) * R.k ≤ s.x ^ (12 : ℝ) := by
    have hk5 : (R.k : ℝ) ≤ s.x ^ (5 : ℝ) := (Nat.cast_le.mpr hkr).trans hr
    exact (rank_mul_le hxp (by linarith) hf hk5).trans
      (Real.rpow_le_rpow_of_exponent_le hx1'.le (by norm_num))
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := hx0 s.x (le_trans (le_max_left _ _) hx) N d g0 g1 R.m hd hd4 hd100 hN0 hdN (hs ▸ hN)
    hg0 hg1 (hg g0 hg0 hb0) (hg g1 hg1 hb1) hm' _ Ts hW1 hW2 hTs (hL ▸ hlog)
  exact ⟨T, hT1, hT2.le, hT3, normOne_of_pair hT4⟩
end GlobalTheory.EX
