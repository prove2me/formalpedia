-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.CompactField.exists_compact_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:12:30.661223+00:00
-- url     : https://prove2.me/submissions/5189a6bc-3efb-49e5-8f5a-33c1826be531

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_97.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicUnitaryGroupCompact
import Theorems.hex_17.hex_53.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_exists_lower_bound
import Theorems.hex_92.hex_25.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_continuous_of_fix
import Theorems.hex_a4.hex_be.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_hform_smul
import Theorems.hex_0c.hex_5e.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_hform_col
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactField
variable {K R : Type} [NontriviallyNormedField K] [ProperSpace K] [CommRing R] [Algebra K R] [Module.Finite K R]
  [TopologicalSpace R] [IsModuleTopology K R]
namespace GlobalTheory.CompanionTheory.SaGen.CompactField
theorem _root_.solution {M : ℕ} (c : R →+* R) (hc : ∀ t : K, c (algebraMap K R t) = algebraMap K R t)
    (J : Matrix (Fin M) (Fin M) R) (hne : ∀ u : Fin M → R, u ≠ 0 → Formalism.UG.hform c J u u ≠ 0) :
    ∃ C : Set R, IsCompact C ∧
      ∀ g : Matrix (Fin M) (Fin M) R, Formalism.UG.cT c g * J * g = J → ∀ i j, g i j ∈ C := by
  haveI : IsTopologicalRing R := IsModuleTopology.isTopologicalRing K R
  let e : R ≃ₗ[K] (Fin (Module.finrank K R) → K) := (Module.finBasis K R).equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hes : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hcc : Continuous c := continuous_of_fix c hc
  let U : (Fin M → Fin (Module.finrank K R) → K) → (Fin M → R) := fun w i => e.symm (w i)
  have hU : Continuous U := continuous_pi fun i => hes.comp (continuous_apply i)
  let Q : (Fin M → R) → R := fun u => Formalism.UG.hform c J u u
  have hQ : Continuous Q := by
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    exact ((hcc.comp (continuous_apply i)).mul continuous_const).mul (continuous_apply j)
  let P : (Fin M → Fin (Module.finrank K R) → K) → ℝ := fun w => ‖e (Q (U w))‖
  have hP : Continuous P := (he.comp (hQ.comp hU)).norm
  have hUinj : ∀ w, w ≠ 0 → U w ≠ 0 := by
    intro w hw h
    apply hw
    funext i
    have := congrFun h i
    simpa [U] using this
  have hpos : ∀ w, w ≠ 0 → 0 < P w := by
    intro w hw
    refine norm_pos_iff.2 fun h => ?_
    exact hne _ (hUinj w hw) (e.map_eq_zero_iff.1 h)
  have hom : ∀ (t : K) w, P (t • w) = ‖t‖ ^ 2 * P w := by
    intro t w
    have h1 : U (t • w) = t • U w := by
      funext i
      simp [U]
    simp only [P, Q]
    rw [h1, hform_smul c hc, map_smul, norm_smul, norm_pow]
  obtain ⟨m, hm, hmP⟩ := exists_lower_bound (K := K) P hP hpos hom
  let A : ℝ := ∑ j, ‖e (J j j)‖
  have hA : ∀ j, ‖e (J j j)‖ ≤ A := fun j =>
    Finset.single_le_sum (f := fun j => ‖e (J j j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  refine ⟨e.symm '' Metric.closedBall 0 (Real.sqrt (A / m)),
    (isCompact_closedBall _ _).image hes, fun g hg i j => ?_⟩
  refine ⟨e (g i j), ?_, e.symm_apply_apply _⟩
  let w : Fin M → Fin (Module.finrank K R) → K := fun i => e (g i j)
  have hw : P w = ‖e (J j j)‖ := by
    have h1 : U w = fun i => g i j := by
      funext i
      simp [U, w]
    simp only [P, Q]
    rw [h1, hform_col, hg]
  have h2 := hmP w
  rw [hw] at h2
  have h3 : ‖w‖ ^ 2 ≤ A / m := by
    rw [le_div_iff₀ hm]
    linarith [hA j]
  have h4 : ‖w‖ ≤ Real.sqrt (A / m) := Real.le_sqrt_of_sq_le h3
  have h5 : ‖e (g i j)‖ ≤ ‖w‖ := norm_le_pi_norm w i
  simpa using h5.trans h4
end GlobalTheory.CompanionTheory.SaGen.CompactField
