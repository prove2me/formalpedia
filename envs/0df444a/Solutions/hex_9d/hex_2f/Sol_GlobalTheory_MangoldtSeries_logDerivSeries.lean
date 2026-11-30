-- Prove2me | solution 1 for GlobalTheory.MangoldtSeries.logDerivSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:06:18.921628+00:00
-- url     : https://prove2.me/submissions/62aa912c-5540-4b6a-9102-3d6c0dc4c9cb

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0ZeroFreeRegionBoundStatement
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicit
import Theorems.hex_85.hex_a8.Thm_GlobalTheory_MangoldtSeries_tendsto_of_partial_sums
import Theorems.hex_80.hex_65.Thm_GlobalTheory_MangoldtSeries_norm_sub_primitive_le
import Theorems.hex_ed.hex_b8.Thm_GlobalTheory_MangoldtSeries_exp_neg_sqrt_le
import Theorems.hex_d6.hex_bd.Thm_GlobalTheory_MangoldtSeries_natLog_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_c4.Thm_GlobalTheory_T_exists_norm_psi0_le_exp_sqrt_log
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
open Finset ArithmeticFunction Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.MangoldtSeries
namespace GlobalTheory.MangoldtSeries
theorem _root_.solution : GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount →
    Formalism.ZeroFreeDirichlet.ZFRDirichlet → Formalism.HermitianLattices.GL2a2.LogDerivSeries := by
  intro hZ hX hD hC hZF
  unfold Formalism.HermitianLattices.GL2a2.LogDerivSeries
  intro q _ χ hχ
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  obtain ⟨C, c, hc, hψ⟩ :=
    GlobalTheory.T.exists_norm_psi0_le_exp_sqrt_log hZ hX hD hC hZF χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have hχ1 : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  have hA : ∀ N : ℕ, 2 ≤ N →
      ‖∑ n ∈ Icc 1 N, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        (|C| * 24 / c ^ 4 + 6 / Real.log 2 * Real.log q) * N / Real.log N ^ 2 := by
    intro N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hlog : 0 < Real.log N := Real.log_pos hN1
    have h1 := norm_sub_primitive_le χ N
    have h2 : ‖∑ n ∈ Icc 1 N, ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤
        C * N * Real.exp (-c * Real.sqrt (Real.log N)) := by
      have h := hψ N (by exact_mod_cast hN)
      unfold Formalism.MainNotions.GlobalTheoryTheory.psi0 at h
      rw [if_neg hχ1, sub_zero, Nat.floor_natCast] at h
      exact h
    have h3 := exp_neg_sqrt_le c (Real.log N) hc hlog
    have h4 := natLog_le N hN
    have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have e1 : (Nat.log 2 N : ℝ) * Real.log q ≤ (6 / Real.log 2 * N / Real.log N ^ 2) * Real.log q :=
      mul_le_mul_of_nonneg_right h4 hlq
    have e2 : C * N * Real.exp (-c * Real.sqrt (Real.log N)) ≤
        |C| * N * (24 / c ^ 4 / Real.log N ^ 2) := by
      calc C * N * Real.exp (-c * Real.sqrt (Real.log N)) ≤
            |C| * N * Real.exp (-c * Real.sqrt (Real.log N)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg N))
              (Real.exp_pos _).le
        _ ≤ |C| * N * (24 / c ^ 4 / Real.log N ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hfin : (|C| * 24 / c ^ 4 + 6 / Real.log 2 * Real.log q) * N / Real.log N ^ 2 =
        (6 / Real.log 2 * N / Real.log N ^ 2) * Real.log q + |C| * N * (24 / c ^ 4 / Real.log N ^ 2) := by
      ring
    have htri := norm_add_le
      (∑ n ∈ Icc 1 N, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q) -
        ∑ n ∈ Icc 1 N, ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor))
      (∑ n ∈ Icc 1 N, ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor))
    rw [sub_add_cancel] at htri
    linarith
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hne : DirichletCharacter.LFunction χ 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have hG : ContinuousAt (fun s : ℝ => -(deriv (DirichletCharacter.LFunction χ) (s : ℂ) /
      DirichletCharacter.LFunction χ (s : ℂ))) 1 := by
    have hcont : ContinuousAt (fun z : ℂ => -(deriv (DirichletCharacter.LFunction χ) z /
        DirichletCharacter.LFunction χ z)) ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_one]
      exact ((hdiff.deriv.continuous.continuousAt).div hdiff.continuous.continuousAt hne).neg
    exact hcont.comp Complex.continuous_ofReal.continuousAt
  have hL : ∀ s : ℝ, 1 < s → LSeriesHasSum (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) (s : ℂ)
      (-(deriv (DirichletCharacter.LFunction χ) (s : ℂ) / DirichletCharacter.LFunction χ (s : ℂ))) := by
    intro s hs
    have hre : 1 < (s : ℂ).re := by simpa using hs
    have hfun : (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) =
        ((fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ))) := by
      ext n
      simp [mul_comm]
    rw [hfun, LSeriesHasSum_iff]
    refine ⟨DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre, ?_⟩
    rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre]
    have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (s : ℂ)] LSeries (fun n : ℕ => χ (n : ZMod q)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre] with z hz
      exact DirichletCharacter.LFunction_eq_LSeries χ hz
    rw [hev.deriv_eq, DirichletCharacter.LFunction_eq_LSeries χ hre, neg_div]
  have h := tendsto_of_partial_sums (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod q))
    (|C| * 24 / c ^ 4 + 6 / Real.log 2 * Real.log q)
    (fun s : ℝ => -(deriv (DirichletCharacter.LFunction χ) (s : ℂ) /
      DirichletCharacter.LFunction χ (s : ℂ))) hA hG hL
  simp only [Complex.ofReal_one] at h
  exact h
end GlobalTheory.MangoldtSeries
