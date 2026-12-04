-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.TensIrr.commutant_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:23:39.952803+00:00
-- url     : https://prove2.me/submissions/db213f5e-416c-408c-a416-1310c4d24496

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_62.hex_40.Thm_Formalism_L2_SG_Pf_IdBlocks2_TensIrr_form_scalar
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.TensIrr
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable (tens : (∀ i, V i) → W) (hin : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
  (hspan : Submodule.span ℂ (Set.range tens) = ⊤)
include hin hspan
namespace Formalism.L2.SG.Pf.IdBlocks2.TensIrr
theorem _root_.solution [FiniteDimensional ℂ W] [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Nontrivial (V i)]
    {G : Type*} (H : Set G) (π : G → (W →ₗ[ℂ] W)) (hiso : ∀ s ∈ H, ∀ p q, ⟪π s p, π s q⟫_ℂ = ⟪p, q⟫_ℂ)
    (A : ∀ i, Set (V i →ₗ[ℂ] V i)) (hAiso : ∀ i, ∀ a ∈ A i, ∀ p q, ⟪a p, a q⟫_ℂ = ⟪p, q⟫_ℂ)
    (hAsurj : ∀ i, ∀ a ∈ A i, Function.Surjective a)
    (hAirr : ∀ i, ∀ S : Submodule ℂ (V i), (∀ a ∈ A i, ∀ x ∈ S, a x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hlift : ∀ i, ∀ a ∈ A i, ∃ s ∈ H, ∀ x, π s (tens x) = tens (Function.update x i (a (x i))))
    (T : W →ₗ[ℂ] W) (hT : ∀ s ∈ H, ∀ w, T (π s w) = π s (T w)) :
    ∃ c : ℂ, ∀ w, T w = c • w := by
  classical
  have hunit : ∀ i, ∃ e : V i, ⟪e, e⟫_ℂ = 1 := by
    intro i
    obtain ⟨e, he⟩ := exists_norm_eq (V i) (zero_le_one : (0 : ℝ) ≤ 1)
    exact ⟨e, by rw [inner_self_eq_norm_sq_to_K, he]; simp⟩
  choose e he using hunit
  have hinvar : ∀ i, ∀ a ∈ A i, ∀ z x : ∀ i, V i,
      ⟪tens (Function.update z i (a (z i))), T (tens (Function.update x i (a (x i))))⟫_ℂ =
        ⟪tens z, T (tens x)⟫_ℂ := by
    intro i a ha z x
    obtain ⟨s, hs, hsx⟩ := hlift i a ha
    rw [← hsx z, ← hsx x, hT s hs, hiso s hs]
  have hstep : ∀ (i : ι) (z x : ∀ i, V i),
      ⟪tens z, T (tens x)⟫_ℂ = ⟪z i, x i⟫_ℂ *
        ⟪tens (Function.update z i (e i)), T (tens (Function.update x i (e i)))⟫_ℂ := by
    intro i z x
    have hMinner : ∀ p q, ⟪p, (LinearMap.adjoint (intersection_update_fsHerm_neg_one tens hin hspan z i) ∘ₗ T ∘ₗ intersection_update_fsHerm_neg_one tens hin hspan x i) q⟫_ℂ =
        ⟪tens (Function.update z i p), T (tens (Function.update x i q))⟫_ℂ := by
      intro p q
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      rfl
    obtain ⟨κ, hκ⟩ := form_scalar (A i) (hAiso i) (hAsurj i) (hAirr i)
      (LinearMap.adjoint (intersection_update_fsHerm_neg_one tens hin hspan z i) ∘ₗ T ∘ₗ intersection_update_fsHerm_neg_one tens hin hspan x i) (by
        intro a ha p q
        rw [hMinner, hMinner]
        have h1 := hinvar i a ha (Function.update z i p) (Function.update x i q)
        simpa using h1)
    have hκ' : ∀ p q, ⟪tens (Function.update z i p), T (tens (Function.update x i q))⟫_ℂ = κ * ⟪p, q⟫_ℂ := by
      intro p q
      rw [← hMinner, hκ, inner_smul_right]
    have h1 := hκ' (z i) (x i)
    simp only [Function.update_eq_self] at h1
    rw [h1, hκ' (e i) (e i), he i, mul_one, mul_comm]
  have hfill : ∀ s : Finset ι, ∀ z x : ∀ i, V i,
      ⟪tens z, T (tens x)⟫_ℂ = (∏ j ∈ s, ⟪z j, x j⟫_ℂ) * ⟪tens (fill e z s), T (tens (fill e x s))⟫_ℂ := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro z x
      have hz : fill e z ∅ = z := funext fun i => by simp [fill]
      have hx : fill e x ∅ = x := funext fun i => by simp [fill]
      rw [hz, hx, Finset.prod_empty, one_mul]
    · intro j t hj ih z x
      rw [ih z x, hstep j (fill e z t) (fill e x t), Finset.prod_insert hj]
      have hz : Function.update (fill e z t) j (e j) = fill e z (insert j t) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [fill]
        · simp [fill, Function.update_apply, hk]
      have hx : Function.update (fill e x t) j (e j) = fill e x (insert j t) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [fill]
        · simp [fill, Function.update_apply, hk]
      have hzj : fill e z t j = z j := by simp [fill, hj]
      have hxj : fill e x t j = x j := by simp [fill, hj]
      rw [hz, hx, hzj, hxj]
      ring
  refine ⟨⟪tens e, T (tens e)⟫_ℂ, fun w => ?_⟩
  have hT' : T = (⟪tens e, T (tens e)⟫_ℂ) • LinearMap.id := by
    apply LinearMap.ext_on_range hspan
    intro x
    apply eq_of_inner_tens tens hspan
    intro z
    have hu : fill e z Finset.univ = e := funext fun i => by simp [fill]
    have hu' : fill e x Finset.univ = e := funext fun i => by simp [fill]
    rw [hfill Finset.univ z x, hu, hu', LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, hin]
    ring
  have h2 := LinearMap.congr_fun hT' w
  rw [LinearMap.smul_apply, LinearMap.id_apply] at h2
  exact h2
end Formalism.L2.SG.Pf.IdBlocks2.TensIrr
