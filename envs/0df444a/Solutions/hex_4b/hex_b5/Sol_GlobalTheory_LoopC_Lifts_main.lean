-- Prove2me | solution 1 for GlobalTheory.LoopC.Lifts.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:07:49.568894+00:00
-- url     : https://prove2.me/submissions/24c14295-11d0-47c2-9f58-53061d1523ca

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_12.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentativesStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotent
import Theorems.hex_e5.hex_51.Thm_GlobalTheory_LoopC_Lifts_ideal_reps
import Theorems.hex_11.hex_a5.Thm_GlobalTheory_LoopC_Lifts_ddS_ne_zero
import Theorems.hex_71.hex_95.Thm_GlobalTheory_LoopC_Lifts_hyp_fe
import Theorems.hex_0d.hex_eb.Thm_GlobalTheory_LoopC_Lifts_expand
import Theorems.hex_5d.hex_17.Thm_GlobalTheory_LoopC_Lifts_fun_reps
import Theorems.hex_99.hex_72.Thm_GlobalTheory_LoopC_Lifts_coef_mem
import Theorems.hex_91.hex_da.Thm_GlobalTheory_LoopC_Lifts_eichler_moved
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Lifts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace GlobalTheory.LoopC.Lifts
theorem _root_.solution : ∀ (D : D7) (u u' : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), Stand D u u' → IsBase D u F0 → IsRowLat D F0 Λ → IsSplit D F0 Λ → ∀ (P : LatW D) (s : ℕ) (Q : ℝ), SubOK D (L0X D Λ (lf D F0)) P s Q → ∃ reps : Finset (P →ₗ[𝓞 D.host.E] (hS D).V), (reps.card : ℝ) ≤ NT D u ^ (2 * D.R.rS) * Q ^ D.R.rS ∧ (∀ φ ∈ reps, ∀ p, φ p ∈ XLam Λ (lf D F0)) ∧ ∀ φ : P →ₗ[𝓞 D.host.E] (hS D).V, (∀ p, φ p ∈ XLam Λ (lf D F0)) → ∃ φ₀ ∈ reps, ∃ n ∈ N1 D Λ (lf D F0), ∀ p : P, n (D.sp.iXY 0 (p : (D.sp.X 0).V) + φ p) = D.sp.iXY 0 (p : (D.sp.X 0).V) + φ₀ p := by
  intro D u u' F0 Λ hSt hB hR hS' P s Q hP
  obtain ⟨S, hc, hS₀⟩ := fun_reps hSt hB hR hS' hP
  let B : AddSubgroup (P →ₗ[𝓞 D.host.E] 𝓞 D.host.E) :=
    { carrier := {ψ | ∃ v ∈ L0X D Λ (lf D F0), ∀ p : P, ((ψ p : 𝓞 D.host.E) : D.host.E) = (D.sp.X 0).hT v p}
      zero_mem' := ⟨0, Submodule.zero_mem _, fun p => by simp⟩
      add_mem' := by
        rintro a b ⟨v, hv, e⟩ ⟨w, hw, e'⟩
        exact ⟨v + w, Submodule.add_mem _ hv hw, fun p => by simp [e, e']⟩
      neg_mem' := by
        rintro a ⟨v, hv, e⟩
        exact ⟨-v, Submodule.neg_mem _ hv, fun p => by simp [e]⟩ }
  have hI := fun a => ideal_reps (coefI D a) (zpow_ne_zero _ (ddS_ne_zero D)) B S hS₀
  choose c hcI hgen using hI
  let j : Fin D.R.rS → ((P →ₗ[𝓞 D.host.E] D.host.E) →ₗ[𝓞 D.host.E] (P →ₗ[𝓞 D.host.E] (hS D).V)) := fun a =>
    LinearMap.llcomp (𝓞 D.host.E) P D.host.E (hS D).V
      ((LinearMap.toSpanSingleton D.host.E (hS D).V (F0.e a)).restrictScalars (𝓞 D.host.E))
  have hj : ∀ a χ p, j a χ p = χ p • F0.e a := fun _ _ _ => rfl
  have hmem : ∀ a, ∀ x ∈ coefI D a, x • F0.e a ∈ XLam Λ (lf D F0) := by
    intro a x hx
    rw [hR.2.2]
    exact Submodule.subset_span ⟨a, x, hx, rfl⟩
  let rep : (Fin D.R.rS → (P →ₗ[𝓞 D.host.E] 𝓞 D.host.E)) → (P →ₗ[𝓞 D.host.E] (hS D).V) := fun g =>
    ∑ a, j a (c a • (Algebra.linearMap (𝓞 D.host.E) D.host.E ∘ₗ g a))
  refine ⟨(Fintype.piFinset fun _ => S).image rep, ?_, ?_, fun φ hφ => ?_⟩
  · refine le_trans (Nat.cast_le.2 Finset.card_image_le) ?_
    rw [Fintype.card_piFinset_const, Nat.cast_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc _
  · intro φ hφ p
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hφ
    simp only [rep, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [hj]
    apply hmem
    have := (coefI D a : Submodule (𝓞 D.host.E) D.host.E).smul_mem (g a p) (hcI a)
    rw [Algebra.smul_def, mul_comm] at this
    exact this
  · let co : Fin D.R.rS → (P →ₗ[𝓞 D.host.E] D.host.E) := fun a =>
      ((hS D).hT (D.sp.hypF a)).restrictScalars (𝓞 D.host.E) ∘ₗ φ
    have h1 := fun a => hgen a ((moved (lf D F0) Λ P).comap (j a).toAddMonoidHom) (by
      rintro x hx ψ ⟨v, hv, e⟩
      refine eichler_moved hB hR hS' hv (hmem a x hx) _ fun p => ?_
      change j a _ p = _
      rw [hj, smul_smul, ← e p, mul_comm]
      rfl) (co a) (fun p => coef_mem hB a (by rw [← hR.2.2]; exact hφ p))
    choose g hg hg' using h1
    have h2 : φ - rep g ∈ moved (lf D F0) Λ P := by
      have h3 : φ = ∑ a, j a (co a) := by
        ext p
        have hx : φ p ∈ Submodule.span D.host.E (Set.range D.sp.hypE) := by
          rw [← hB.1]; exact (hφ p).2
        rw [LinearMap.sum_apply, expand (hS D) D.sp.hypE D.sp.hypF (hyp_fe D) hx]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hj, hB.1]
        rfl
      have h4 := (moved (lf D F0) Λ P).sum_mem (t := Finset.univ) fun a _ => hg' a
      convert h4 using 1
      conv_lhs => rw [h3]
      simp only [rep, ← Finset.sum_sub_distrib, ← map_sub]
      rfl
    obtain ⟨-, n, hn, e⟩ := h2
    refine ⟨rep g, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 hg), n, hn, fun p => ?_⟩
    rw [map_add, e, integralUnipotentFixingFrame_fixes_isotropic hn (hφ p).2, LinearMap.sub_apply]
    abel
end GlobalTheory.LoopC.Lifts
