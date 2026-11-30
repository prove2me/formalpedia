-- Prove2me | solution 1 for UpperTheory.G2.szEatI_of_stepA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:22.347327+00:00
-- url     : https://prove2.me/submissions/8c3d8970-b48e-4e0a-91f9-ccc437d5751b

import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
import Definitions.hex_5a.hex_e9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimeLogOverP
import Definitions.hex_fa.hex_c3.Def_Development_AutomorphicArithmetic_OrbitLabellings_SumLogMulMaxZeroLeOfOddAddOrderOf
import Definitions.hex_f2.hex_87.Def_Development_AutomorphicArithmetic_OrbitLabellings_SzEatIFree
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_da.Thm_PI_SzEatI_W_card_le_of_le
import Theorems.hex_11.hex_db.Thm_PI_SzEatI_W_prime_weighted_remainder_bound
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
import Theorems.hex_88.hex_a4.Thm_UpperTheory_sum_log_mul_max_zero_le_of_odd_addOrderOf
import Theorems.hex_9f.hex_16.Thm_sum_log_p_over_p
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
open UpperTheory UpperTheory.G2
open Formalism.BasicNotions Formalism.MainNotions.G PI.SzEatI.W
namespace UpperTheory.G2
theorem _root_.solution (hA : StepA) : PI.SzEatI.SzEatI := by
  classical
  intro K ce eps Ct CGam Cc CT2 PK
  obtain ⟨x0, hx0⟩ := hA K eps
  obtain ⟨C, hC, x1, hx1⟩ := UpperTheory.sum_log_mul_max_zero_le_of_odd_addOrderOf ce eps Ct CGam Cc CT2 PK
  have hc1 : 0 ≤ c1 ce := by unfold c1; positivity
  refine ⟨c1 ce + 1 + C, by positivity, max x0 x1, ?_⟩
  intro D L P hU hx hSz j hj S hS
  obtain ⟨hbb, hR0, hYR, hY1, hlog⟩ := hx0 D L hU.1 (le_trans (le_max_left _ _) hx) hSz
  have hX := hx1 D L P hU (le_trans (le_max_right _ _) hx) hSz j hj (S.filter fun p => IsCs D p) (by
    intro p hp
    obtain ⟨hpS, hcs⟩ := Finset.mem_filter.1 hp
    exact ⟨(hS p hpS).1, hcs.1, hcs.2.1, (hS p hpS).2.2.2⟩)
  have hXs : ∑ p ∈ S, Real.log p * EatX L ce j p ≤
      C * (D.R.f : ℝ) * L.sc.b * Real.log (L.sc.X'' D.R.n) := by
    refine le_trans ?_ hX
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    unfold EatX
    split_ifs
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.log_natCast_nonneg p)
    · simp
  set Y := L.sc.X'' D.R.n with hYdef
  set f : ℝ := (D.R.f : ℝ) with hfdef
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have hb : 0 ≤ L.sc.b := (Real.exp_pos _).le
  have hpt : ∀ p ∈ S, Real.log p * (EatI L K ce j p -
      max 0 ((∑ z ∈ kindA D p, FOrb D j p z) / (nP D p : ℝ))) ≤
      c1 ce * f * L.sc.b * (Real.log p / p) + f * Rt L K + Real.log p * EatX L ce j p := by
    intro p hp
    obtain ⟨hpr, -, -, hpY⟩ := hS p hp
    have h := prime_weighted_remainder_bound K ce D L hSz hbb j hj p hpr hpY
    unfold rest at h
    rw [mul_sub] at h
    linarith
  have hM : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log Y :=
    sum_log_p_over_p Y hY1 S (fun p hp => ⟨(hS p hp).1, (hS p hp).2.2.2⟩)
  have hcard : (S.card : ℝ) ≤ Y :=
    card_le_of_le S Y (by linarith) (fun p hp => ⟨(hS p hp).1.one_lt.le, (hS p hp).2.2.2⟩)
  calc ∑ p ∈ S, Real.log p * (EatI L K ce j p -
        max 0 ((∑ z ∈ kindA D p, FOrb D j p z) / (nP D p : ℝ)))
      ≤ ∑ p ∈ S, (c1 ce * f * L.sc.b * (Real.log p / p) + f * Rt L K + Real.log p * EatX L ce j p) :=
        Finset.sum_le_sum hpt
    _ = c1 ce * f * L.sc.b * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) + (S.card : ℝ) * (f * Rt L K) +
          ∑ p ∈ S, Real.log p * EatX L ce j p := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ c1 ce * f * L.sc.b * Real.log Y + Y * (f * Rt L K) + C * f * L.sc.b * Real.log Y := by
        have h0 : 0 ≤ c1 ce * f * L.sc.b := mul_nonneg (mul_nonneg hc1 hf) hb
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hM h0)
          (mul_le_mul_of_nonneg_right hcard (mul_nonneg hf hR0))) hXs
    _ = c1 ce * f * L.sc.b * Real.log Y + f * (Y * Rt L K) + C * f * L.sc.b * Real.log Y := by ring
    _ ≤ c1 ce * f * L.sc.b * Real.log Y + f * (L.sc.b * Real.log Y) + C * f * L.sc.b * Real.log Y := by
        refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hf)) le_rfl
        calc Y * Rt L K ≤ L.sc.b := hYR
          _ = L.sc.b * 1 := by ring
          _ ≤ L.sc.b * Real.log Y := mul_le_mul_of_nonneg_left hlog hb
    _ = (c1 ce + 1 + C) * f * L.sc.b * Real.log Y := by ring
end UpperTheory.G2
