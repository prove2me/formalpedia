-- Prove2me | solution 1 for GlobalTheory.ExtRep.exists_extremal_same_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:09:16.140152+00:00
-- url     : https://prove2.me/submissions/a100d099-13ac-4310-926c-207e9240df3d

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_e0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKStableOfMemLowKSub
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImage
import Theorems.hex_1b.hex_ec.Thm_GlobalTheory_ExtRep_exists_proj_comm
import Theorems.hex_83.hex_9a.Thm_GlobalTheory_ExtRep_exists_ext_mem
import Theorems.hex_56.hex_e9.Thm_GlobalTheory_ExtRep_wt_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8d.hex_cc.Thm_Formalism_IndefR_FWT_diag_mem
import Theorems.hex_88.hex_0d.Thm_Formalism_IndefR_FWT_isWtOn_smul
import Theorems.hex_e6.hex_5d.Thm_Formalism_IndefR_FWT_kset_uj
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f7.hex_99.Thm_GlobalTheory_LowKProj_apply_mem
import Theorems.hex_70.hex_bd.Thm_GlobalTheory_LowKProj_fix_of_mem
import Theorems.hex_03.hex_22.Thm_GlobalTheory_exists_kStable_of_mem_lowKSub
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.MainNotions.S Formalism.IndefR.FWT Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ExtRep
namespace GlobalTheory.ExtRep
theorem _root_.solution : ∀ (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : Type) [AddCommGroup X] [Module ℂ X] (ε : Fin n → Bool) (lam μ : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (π : Matrix (Fin n) (Fin n) ℂ → (X →ₗ[ℂ] X)) (L : Submodule ℂ H) (φ : H →ₗ[ℂ] X) (v : H), IsURepOn (UJset ε) σ → L ≤ lowKSub ε lam σ → IsKStableOn ε σ L → (∀ k ∈ Formalism.REAL.Kset ε, ∀ x ∈ L, φ (σ k x) = π k (φ x)) → v ∈ L → ‖v‖ = 1 → (∀ t : Fin n → ℝ, π (Matrix.diagonal fun a => Complex.exp ((t a : ℂ) * Complex.I)) (φ v) = Complex.exp (((∑ a, μ a * t a : ℝ) : ℂ) * Complex.I) • φ v) → (∀ (ν : Fin n → ℝ) (y : X), y ∈ Submodule.span ℂ {z | ∃ k ∈ Formalism.REAL.Kset ε, z = π k (φ v)} → y ≠ 0 → (∀ t : Fin n → ℝ, π (Matrix.diagonal fun a => Complex.exp ((t a : ℂ) * Complex.I)) y = Complex.exp (((∑ a, ν a * t a : ℝ) : ℂ) * Complex.I) • y) → ∑ a : Fin n, ν a * (if ε a then -((a : ℕ) : ℝ) else ((a : ℕ) : ℝ)) ≤ ∑ a : Fin n, μ a * (if ε a then -((a : ℕ) : ℝ) else ((a : ℕ) : ℝ))) → ∃ x ∈ L, ‖x‖ = 1 ∧ IsWtOn (Formalism.REAL.Kset ε) σ (fun a => Formalism.QuantumDeterminants.lowK ε lam (revNeg ε a)) x ∧ φ x = φ v := by
  intro n H _ _ X _ _ ε lam μ σ π L φ v hσ hL hLs hφ hv hv1 hwt hmax
  set U : Submodule ℂ H := Submodule.span ℂ {z | ∃ k ∈ Formalism.REAL.Kset ε, z = σ k v} with hUdef
  have hUL : U ≤ L := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact hLs k hk v hv)
  have hfd : FiniteDimensional ℂ U := by
    obtain ⟨S, h1, h2, h3⟩ := GlobalTheory.exists_kStable_of_mem_lowKSub n ε lam H σ v (hL hv)
    have : U ≤ S := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact h2 k hk v h3)
    exact Submodule.finiteDimensional_of_le this
  have hUs : IsKStableOn ε σ U := by
    intro g hg w hw
    have : U ≤ U.comap (σ g : H →ₗ[ℂ] H) := Submodule.span_le.2 (by
      rintro _ ⟨k, hk, rfl⟩
      refine Submodule.subset_span ⟨g * k, Formalism.REAL.Kset_mul ε hg hk, ?_⟩
      rw [hσ.1.2 g (kset_uj hg) k (kset_uj hk)]
      rfl)
    exact this hw
  have h1K : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Formalism.REAL.Kset ε := by
    have := diag_mem (ε := ε) (fun _ => 0)
    simpa using this
  have hvU : v ∈ U := Submodule.subset_span ⟨1, h1K, by rw [hσ.1.1]; rfl⟩
  have hUφ : ∀ u ∈ U, φ u ∈ Submodule.span ℂ {z | ∃ k ∈ Formalism.REAL.Kset ε, z = π k (φ v)} := by
    have : U ≤ (Submodule.span ℂ {z | ∃ k ∈ Formalism.REAL.Kset ε, z = π k (φ v)}).comap φ :=
      Submodule.span_le.2 (by
        rintro _ ⟨k, hk, rfl⟩
        exact Submodule.subset_span ⟨k, hk, hφ k hk v hv⟩)
    exact fun u hu => this hu
  have hU0s : IsKStableOn ε σ (U ⊓ LinearMap.ker φ) := by
    intro k hk w hw
    refine ⟨hUs k hk w hw.1, ?_⟩
    have h1 : φ w = 0 := hw.2
    show φ (σ k w) = 0
    rw [hφ k hk w (hUL hw.1), h1, map_zero]
  haveI : FiniteDimensional ℂ ↥(U ⊓ LinearMap.ker φ) := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨E, hE, hc⟩ := exists_proj_comm hσ (U ⊓ LinearMap.ker φ) hU0s
  have hU1s : IsKStableOn ε σ (U ⊓ LinearMap.ker (E : H →ₗ[ℂ] H)) := by
    intro k hk w hw
    refine ⟨hUs k hk w hw.1, ?_⟩
    have h1 : E w = 0 := hw.2
    show E (σ k w) = 0
    rw [hc k hk, h1, map_zero]
  haveI : FiniteDimensional ℂ ↥(U ⊓ LinearMap.ker (E : H →ₗ[ℂ] H)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hinj : ∀ w ∈ U ⊓ LinearMap.ker (E : H →ₗ[ℂ] H), φ w = 0 → w = 0 := by
    intro w hw h
    have h1 : E w = 0 := hw.2
    rw [← GlobalTheory.LowKProj.fix_of_mem hE w ⟨hw.1, h⟩, h1]
  have hv0 : E v ∈ U ⊓ LinearMap.ker φ := GlobalTheory.LowKProj.apply_mem hE v
  have hEv1 : E (v - E v) = 0 := by rw [map_sub, GlobalTheory.LowKProj.fix_of_mem hE _ hv0, sub_self]
  have hv1m : v - E v ∈ U ⊓ LinearMap.ker (E : H →ₗ[ℂ] H) := ⟨U.sub_mem hvU hv0.1, hEv1⟩
  have hφ1 : φ (v - E v) = φ v := by
    have h1 : φ (E v) = 0 := hv0.2
    rw [map_sub, h1, sub_zero]
  have hw1 : IsWtOn (Formalism.REAL.Kset ε) σ μ (v - E v) := by
    intro θ hθ
    rw [← sub_eq_zero]
    refine hinj _ (Submodule.sub_mem _ (hU1s _ hθ _ hv1m) (Submodule.smul_mem _ _ hv1m)) ?_
    rw [map_sub, hφ _ hθ _ (hUL hv1m.1), map_smul, hφ1, hwt, sub_self]
  have hw2 : IsWtOn (Formalism.REAL.Kset ε) σ (fun a => Formalism.QuantumDeterminants.lowK ε lam (revNeg ε a)) (v - E v) := by
    by_cases h0 : v - E v = 0
    · intro θ hθ
      rw [h0, map_zero, smul_zero]
    · obtain ⟨u, hu, hu0, hwu⟩ := exists_ext_mem hσ (lam := lam) _ hU1s
        (inf_le_left.trans (hUL.trans hL)) hv1m h0
      have h1 := hmax (fun a => Formalism.QuantumDeterminants.lowK ε lam (revNeg ε a)) (φ u) (hUφ u hu.1)
        (fun h => hu0 (hinj u hu h)) (fun t => by
          rw [← hφ _ (diag_mem t) u (hUL hu.1), hwu t (diag_mem t), map_smul])
      rw [← wt_eq hσ (hL (hUL hv1m.1)) h0 hw1 h1]
      exact hw1
  by_cases h0 : E v = 0
  · rw [h0, sub_zero] at hw2
    exact ⟨v, hv, hv1, hw2, rfl⟩
  · obtain ⟨u, hu, hu0, hwu⟩ := exists_ext_mem hσ (lam := lam) _ hU0s
      (inf_le_left.trans (hUL.trans hL)) hv0 h0
    have horth : ∀ w ∈ U ⊓ LinearMap.ker φ, ⟪v - E v, w⟫_ℂ = 0 := by
      intro w hw
      rw [← GlobalTheory.LowKProj.fix_of_mem hE w hw, ← hE.2.1, hEv1, inner_zero_left]
    have hm : (((‖E v‖ / ‖u‖ : ℝ) : ℂ) • u) ∈ U ⊓ LinearMap.ker φ := Submodule.smul_mem _ _ hu
    have hnm : ‖(((‖E v‖ / ‖u‖ : ℝ) : ℂ) • u)‖ = ‖E v‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu0)]
    refine ⟨(v - E v) + ((‖E v‖ / ‖u‖ : ℝ) : ℂ) • u, L.add_mem (hUL hv1m.1) (hUL hm.1), ?_, ?_, ?_⟩
    · have p1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (horth _ hm)
      have p2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (horth _ hv0)
      rw [sub_add_cancel, hv1] at p2
      rw [hnm, ← p2] at p1
      exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).1 p1
    · intro θ hθ
      rw [map_add, hw2 θ hθ, isWtOn_smul hwu _ θ hθ, smul_add]
    · have h1 : φ (((‖E v‖ / ‖u‖ : ℝ) : ℂ) • u) = 0 := hm.2
      rw [map_add, hφ1, h1, add_zero]
end GlobalTheory.ExtRep
