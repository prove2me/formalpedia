-- Prove2me | solution 1 for GlobalTheory.DSSU.Triv.classS_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:41:53.821788+00:00
-- url     : https://prove2.me/submissions/bddbeae4-9d95-4d9e-8a15-cca5559fd0b0

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_7e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationRankOne
import Theorems.hex_5c.hex_59.Thm_GlobalTheory_DSSU_Triv_exists_iso_of_irred
import Theorems.hex_47.hex_48.Thm_GlobalTheory_DSSU_Triv_E0_fin_one
import Theorems.hex_d3.hex_b5.Thm_GlobalTheory_DSSU_Triv_Ec_zero_fin_one
import Theorems.hex_46.hex_30.Thm_GlobalTheory_DSSU_Triv_eq_zero_of_sum_fin_one
import Theorems.hex_04.hex_58.Thm_GlobalTheory_DSSU_Triv_above_self
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_DSSU_Triv_lowCh_fin_one_zero
import Theorems.hex_aa.hex_42.Thm_GlobalTheory_DSSU_Triv_gelfVal_fin_one_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.Triv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.DSSU.Triv
theorem _root_.solution (ε : Fin 1 → Bool) : ClassS ε := by
  have hSU : ∀ g ∈ SUset ε, g = 1 := fun g hg => det_eq_one_fin_one g hg.2
  have hpar : ∀ lam : Fin 1 → ℝ, IsParS lam → lam = 0 := fun lam h => eq_zero_of_sum_fin_one lam h.1
  have hpar0 : IsParS (0 : Fin 1 → ℝ) :=
    ⟨by simp, fun a b _ => Subsingleton.elim a b, fun a b => ⟨0, by simp⟩⟩
  refine ⟨famOne, ⟨?_, ?_⟩, ?_⟩
  · intro lam hlam
    obtain rfl := hpar lam hlam
    have hK : IsKTypeS ε 0 (famOne.π 0) (lowCh ε 0) ⊤ := by
      rw [lowCh_fin_one_zero]
      refine ⟨by simp, inferInstance, fun g _ v _ => Submodule.mem_top, fun S' _ _ => eq_bot_or_eq_top S',
        ⟨(1 : ℂ), Submodule.mem_top, one_ne_zero, fun θ _ => by simp [famOne]⟩, ?_⟩
      intro μ v hμ _ _ _
      rw [eq_zero_of_sum_fin_one μ hμ]
      exact above_self _ _
    refine ⟨⟨inferInstance, inferInstance, ⟨⟨rfl, fun a _ b _ => by ext; simp [famOne]⟩,
      fun g _ v => by simp [famOne], fun v => continuousOn_const⟩, fun S _ _ => eq_bot_or_eq_top S, ?_⟩, ?_, ?_, ?_⟩
    · intro μ hμ v w
      haveI := hμ
      exact (continuous_const : Continuous fun _ : SUJ ε => ⟪w, v⟫_ℂ).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro v w _ _
      refine ⟨fun g₀ _ => ⟨Set.univ, fun _ => ⟪w, v⟫_ℂ, isOpen_univ, trivial, contDiffOn_const,
        fun g _ _ => by simp [famOne]⟩, ?_⟩
      intro m g _
      rw [gelfVal_fin_one_zero, zero_mul]
      simp [gelfS, EwordS, cycWord, List.ofFn_succ, E0_fin_one, Ec_zero_fin_one]
    · refine ⟨⊤, hK, fun S hS => ?_⟩
      obtain ⟨v, hvS, hv0, _⟩ := hS.2.2.2.2.1
      rcases eq_bot_or_eq_top S with h | h
      · rw [h, Submodule.mem_bot] at hvS; exact absurd hvS hv0
      · exact h
    · intro μ S hS
      rw [eq_zero_of_sum_fin_one μ hS.1, lowCh_fin_one_zero]
      exact above_self _ _
  · intro lam lam' h h'
    obtain rfl := hpar lam h
    obtain rfl := hpar lam' h'
    exact ⟨fun _ => ⟨Equiv.refl _, fun _ => rfl, rfl⟩, fun _ => ⟨LinearIsometryEquiv.refl ℂ ℂ, fun _ _ _ => rfl⟩⟩
  · intro H' _ _ σ hσ
    obtain ⟨_, hnt, hu, hirr, _⟩ := hσ
    have h1 : ∀ g ∈ SUset ε, σ g = 1 := fun g hg => by rw [hSU g hg]; exact hu.1.1
    obtain ⟨T⟩ := exists_iso_of_irred (fun S hS => hirr S hS (fun g hg v hv => by rw [h1 g hg]; exact hv))
    refine ⟨0, hpar0, T, fun g hg v => ?_⟩
    rw [h1 g hg]
    simp [famOne]
end GlobalTheory.DSSU.Triv
