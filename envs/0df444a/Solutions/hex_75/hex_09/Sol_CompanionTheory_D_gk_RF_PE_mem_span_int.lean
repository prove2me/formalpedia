-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.PE.mem_span_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:33:46.516833+00:00
-- url     : https://prove2.me/submissions/324695af-cbfc-41a8-9a90-5d128708fdcc

import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_5b.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceCoveringDivisor
import Definitions.hex_94.hex_f1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_LogBallEstimates
import Theorems.hex_bc.hex_33.Thm_CompanionTheory_D_gk_RF_PE_span_phi
import Theorems.hex_16.hex_c4.Thm_CompanionTheory_D_gk_RF_PE_atV_smul
import Theorems.hex_08.hex_e6.Thm_CompanionTheory_D_gk_RF_PE_IntM_mul
import Theorems.hex_27.hex_56.Thm_CompanionTheory_D_gk_RF_PE_exists_den
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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
open Matrix NumberField Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF.PE
theorem _root_.solution (hs : ∀ v (a : I.E), I.φ v (star a) = star (I.φ v a)) (W : Submodule I.E (Fin I.n → I.E))
    (b : InfinitePlace I.F → Fin I.n → ℂ) (hb : ∀ v, b v ∈ Wv I W v) :
    b ∈ Submodule.span ℝ {x : InfinitePlace I.F → Fin I.n → ℂ | ∃ u ∈ IntV I, u ∈ W ∧ x = fun v => atV I v u} := by
  classical
  rw [← Finset.univ_sum_single b]
  refine Submodule.sum_mem _ fun v _ => ?_
  have key : ∀ x ∈ Wv I W v, ∀ β : ℂ, (Pi.single v (β • x) : InfinitePlace I.F → Fin I.n → ℂ) ∈ Submodule.span ℝ
      {x : InfinitePlace I.F → Fin I.n → ℂ | ∃ u ∈ IntV I, u ∈ W ∧ x = fun v => atV I v u} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      intro β
      obtain ⟨c, hc, hci⟩ := exists_den w
      have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      let L : (InfinitePlace I.F → ℂ) →ₗ[ℝ] (InfinitePlace I.F → Fin I.n → ℂ) :=
        { toFun := fun γ v' => γ v' • atV I v' ((c : I.E) • w)
          map_add' := fun _ _ => funext fun v' => add_smul _ _ _
          map_smul' := fun r γ => funext fun v' => smul_assoc r (γ v') _ }
      have e : (Pi.single v (β • atV I v w) : InfinitePlace I.F → Fin I.n → ℂ) = L (Pi.single v (β / c)) := by
        funext v'
        by_cases h : v' = v
        · subst h
          show _ = (Pi.single v' (β / c) : InfinitePlace I.F → ℂ) v' • atV I v' ((c : I.E) • w)
          rw [Pi.single_eq_same, Pi.single_eq_same, atV_smul, map_natCast, smul_smul, div_mul_cancel₀ _ hc0]
        · show _ = (Pi.single v (β / c) : InfinitePlace I.F → ℂ) v' • atV I v' ((c : I.E) • w)
          rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_smul]
      rw [e]
      have h1 : (Pi.single v (β / c) : InfinitePlace I.F → ℂ) ∈ Submodule.span ℝ
          (Set.range fun k => fun v => I.φ v (integralBasis I.E k)) := by rw [span_phi I hs]; trivial
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span L h1)
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨integralBasis I.E k • (c : I.E) • w, fun i => ?_, W.smul_mem _ (W.smul_mem _ hw),
        funext fun v' => (atV_smul I v' _ _).symm⟩
      rw [integralBasis_apply]
      exact (RingOfIntegers.basis I.E k).2.mul (hci i)
    | zero => intro β; simp
    | add x y _ _ ihx ihy => intro β; rw [smul_add, Pi.single_add]; exact Submodule.add_mem _ (ihx β) (ihy β)
    | smul a x _ ih => intro β; rw [smul_smul]; exact ih _
  simpa using key _ (hb v) 1
end CompanionTheory.D.gk.RF.PE
