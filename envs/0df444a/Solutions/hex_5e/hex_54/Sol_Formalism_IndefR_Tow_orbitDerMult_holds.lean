-- Prove2me | solution 1 for Formalism.IndefR.Tow.orbitDerMult_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:40:47.503973+00:00
-- url     : https://prove2.me/submissions/93a292ac-9840-48d5-850b-4d134042cc8d

import Definitions.hex_b6.hex_88.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbitDerMult
import Definitions.hex_32.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_MemSpanSmoothVec
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
import Theorems.hex_5a.hex_8a.Thm_Formalism_IndefR_Tow_OrbStPf_uh_mul
import Theorems.hex_09.hex_7e.Thm_Formalism_IndefR_Tow_OrbStPf_exp_mem_UH
import Theorems.hex_0f.hex_54.Thm_Formalism_IndefR_Tow_OrbStPf_rep_mul
import Theorems.hex_60.hex_b4.Thm_Formalism_IndefR_Tow_OrbStPf_rep_one
import Theorems.hex_9e.hex_32.Thm_Formalism_IndefR_Tow_OrbStPf_orbit_eq
import Theorems.hex_fc.hex_2d.Thm_Formalism_IndefR_Tow_OrbStPf_sum_isLittleO
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_92.hex_69.Thm_Formalism_IndefR_Tow_OrbStPf_mem_span_smoothVec
import Theorems.hex_fa.hex_f9.Thm_Formalism_IndefR_Tow_OrbStPf_pds_cons
import Theorems.hex_e3.hex_7d.Thm_Formalism_IndefR_Tow_OrbStPf_pds_nil
import Theorems.hex_da.hex_1e.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_add
import Theorems.hex_31.hex_4c.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_rep_exp
import Theorems.hex_bb.hex_7e.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_rsmul
import Theorems.hex_e2.hex_c7.Thm_Formalism_IndefR_Tow_OrbStPf_word_deriv
import Theorems.hex_8e.hex_c9.Thm_Formalism_IndefR_Tow_OrbStPf_word_lin
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_cons
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_nil
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult MeasureTheory
open scoped ContDiff Matrix Topology
open Asymptotics
open Formalism Formalism.IndefR Formalism.IndefR.Tow
open OrbStPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Tow
theorem _root_.solution (D : D7) : OrbitDerMult D := by
  classical
  intro θ _ V Ss M J χ T hT τ X hX v w hd x
  have hU1 : (1 : Matrix (Fin V.rank) (Fin V.rank) ℂ) ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := by
    change (1 : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ * 1 = gramAt D V τ
    simp
  have hUm : ∀ a ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ b ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ),
      a * b ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := fun a ha b hb => uh_mul _ a b ha hb
  have hρ : ∀ a ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ b ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ),
      M.rep τ (a * b) = (M.rep τ a).comp (M.rep τ b) := fun a ha b hb => rep_mul M τ a b ha hb
  have hexp : ∀ Y ∈ lieAt V τ, ∀ t : ℝ, NormedSpace.exp (t • Y) ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) :=
    fun Y hY t => exp_mem_UH M τ Y hY t
  have hρ1 : M.rep τ 1 = 1 := rep_one M τ
  have hsm : ∀ a, a ∈ M.sm τ ↔ SmoothVec (lieAt V τ) (M.rep τ) a := fun a => by
    unfold DSModel.sm; exact mem_span_smoothVec
  have hu : SmoothVec (lieAt V τ) (M.rep τ) (v τ) := (hsm _).1 (v τ).2
  have hw : SmoothVec (lieAt V τ) (M.rep τ) (w : M.H τ) := (hsm _).1 w.2
  obtain ⟨ℓ, hℓS, hℓ⟩ := hT.cont τ v x
  obtain ⟨SS, C, hSL, hC⟩ := hℓS
  have hut : ∀ t : ℝ, SmoothVec (lieAt V τ) (M.rep τ) (M.rep τ (NormedSpace.exp (t • X)) (v τ)) :=
    fun t => smoothVec_rep_exp hU1 hUm hρ hexp hX t hu
  have hf : ∀ t : ℝ, T v (x * oneP θ V τ X t) = ℓ (M.rep τ (NormedSpace.exp (t • X)) (v τ)) := by
    intro t
    have hs := (hsm _).2 (hut t)
    rw [orbit_eq θ M J χ T hT τ X hX v t hs x]
    exact (hℓ ⟨_, hs⟩).symm
  have hut0 : M.rep τ (NormedSpace.exp ((0 : ℝ) • X)) (v τ) = v τ := by
    simp [hρ1]
  let Dt : ℝ → M.H τ := fun t =>
    M.rep τ (NormedSpace.exp (t • X)) (v τ) + (-1 : ℝ) • (v τ : M.H τ) + (-t) • (w : M.H τ)
  have hDs : ∀ t, SmoothVec (lieAt V τ) (M.rep τ) (Dt t) := fun t =>
    smoothVec_add (smoothVec_add (hut t) (smoothVec_rsmul _ hu)) (smoothVec_rsmul _ hw)
  have hg : ∀ l ∈ SS, (fun t : ℝ => l.foldr (dRep (M.rep τ)) (Dt t)) =o[𝓝 0] (fun t : ℝ => t - 0) := by
    intro l hl
    have hL := hSL l hl
    have hder := word_deriv hU1 hUm hρ hexp hρ1 l hL hX hu hw hd
    refine (hasDerivAt_iff_isLittleO.1 hder).congr_left (fun t => ?_)
    simp only [Dt]
    rw [word_lin hU1 hUm hρ hexp hρ1 l hL hX (smoothVec_add (hut t) (smoothVec_rsmul _ hu)) hw,
      word_lin hU1 hUm hρ hexp hρ1 l hL hX (hut t) hu, hut0]
    simp only [neg_smul, one_smul, sub_eq_add_neg, neg_zero, add_zero]
  have hbig : (fun t => ℓ (Dt t)) =O[𝓝 0]
      (fun t => (SS.map fun l => ‖l.foldr (dRep (M.rep τ)) (Dt t)‖).sum) := by
    refine IsBigO.of_bound |C| (Filter.Eventually.of_forall fun t => ?_)
    have h1 := hC (Dt t) (hDs t)
    have hnn : 0 ≤ (SS.map fun l => ‖l.foldr (dRep (M.rep τ)) (Dt t)‖).sum :=
      List.sum_nonneg (fun a ha => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha; exact norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hnn)
  have ho := hbig.trans_isLittleO (sum_isLittleO SS _ hg)
  rw [← hℓ w, hasDerivAt_iff_isLittleO]
  refine ho.congr_left (fun t => ?_)
  rw [hf t, hf 0, hut0]
  simp only [Dt, map_add, LinearMap.map_smul_of_tower, Complex.real_smul, sub_zero]
  push_cast
  ring
end Formalism.IndefR.Tow
