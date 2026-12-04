-- Prove2me | solution 1 for Formalism.IndefR.Rat.range_adjoint_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:21.22259+00:00
-- url     : https://prove2.me/submissions/e3c4c119-159e-4149-b702-bc7846f3e766

import Mathlib
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_55.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_CoordRat
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
import Theorems.hex_24.hex_f3.Thm_Formalism_IndefR_Rat_star_compat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_48.hex_e0.Thm_Formalism_IndefR_Rat_coord_rat
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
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
open Module NumberField
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData
namespace Formalism.IndefR.Rat
theorem _root_.solution {K : Type} [Field K] [StarRing K] (σ : K →+* ℂ) {F : Type} [AddCommGroup F] [Module K F]
    {FC : Type} [NormedAddCommGroup FC] [InnerProductSpace ℂ FC] [FiniteDimensional ℂ FC]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (jR : F →ₛₗ[σ] FC) (h : F →ₗ⋆[K] F →ₗ[K] K) {ι : Type} (bb : Basis ι K F)
    (hli : LinearIndependent ℂ fun k => jR (bb k)) (hsp : Submodule.span ℂ (Set.range fun k => jR (bb k)) = ⊤)
    (hiso : ∀ x y, ⟪jR x, jR y⟫_ℂ = σ (h x y)) (Θ : FC →ₗ[ℂ] E) {N : ℕ} (ψ : Fin N → Module.Dual ℂ E)
    (hψ : ∀ e, (∀ i, ψ i e = 0) → e = 0) (hr : ∀ i x, ψ i (Θ (jR x)) ∈ Set.range σ) :
    Submodule.span ℂ (jR '' ((LinearMap.range (LinearMap.adjoint Θ)).comap jR : Set F)) =
      LinearMap.range (LinearMap.adjoint Θ) := by
  classical
  have : Finite ι := hli.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hx

  set e : Fin N → E := fun i => (InnerProductSpace.toDual ℂ E).symm (LinearMap.toContinuousLinearMap (ψ i)) with he
  have hei : ∀ i u, ⟪e i, u⟫_ℂ = ψ i u := by
    intro i u
    simp [he, InnerProductSpace.toDual_symm_apply]
  have hspan : Submodule.span ℂ (Set.range e) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    apply hψ
    intro i
    rw [← hei]
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span ⟨i, rfl⟩))

  have hrat : ∀ i, LinearMap.adjoint Θ (e i) ∈
      Submodule.span ℂ (jR '' ((LinearMap.range (LinearMap.adjoint Θ)).comap jR : Set F)) := by
    intro i
    set f : (ι → ℂ) →ₗ[ℂ] FC := Fintype.linearCombination ℂ fun k => jR (bb k) with hf
    have hfinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      rw [hf, Fintype.linearCombination_apply] at hx
      funext k
      exact Fintype.linearIndependent_iff.mp hli x hx k
    have hfr : LinearMap.range f = ⊤ := by rw [hf, Fintype.range_linearCombination, hsp]
    obtain ⟨c, hc⟩ : LinearMap.adjoint Θ (e i) ∈ LinearMap.range f := by rw [hfr]; trivial
    set φ : ι → Module.Dual ℂ FC := fun l => innerₛₗ ℂ (jR (bb l)) with hφ
    have hφinj : ∀ u, (∀ l, φ l u = 0) → u = 0 := by
      intro u hu
      have : u ∈ (Submodule.span ℂ (Set.range fun k => jR (bb k)))ᗮ := by
        rw [Submodule.mem_orthogonal']
        intro v hv
        refine inner_eq_zero_symm.mp (Submodule.span_induction (p := fun v _ => ⟪v, u⟫_ℂ = 0) ?_ ?_ ?_ ?_ hv)
        · rintro _ ⟨l, rfl⟩; exact hu l
        · simp
        · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
        · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
      rw [hsp, Submodule.top_orthogonal_eq_bot] at this
      exact this
    have hfe : ∀ k, f (Pi.single k 1) = jR (bb k) := by
      intro k; simp [hf, Fintype.linearCombination_apply_single]
    have hcoord := coord_rat σ φ hφinj f hfinj
      (fun l k => by rw [hfe]; exact ⟨h (bb l) (bb k), (hiso _ _).symm⟩) c
      (fun l => by
        rw [hc]
        change ⟪jR (bb l), LinearMap.adjoint Θ (e i)⟫_ℂ ∈ Set.range σ
        rw [LinearMap.adjoint_inner_right, ← inner_conj_symm, hei]
        obtain ⟨a, ha⟩ := hr i (bb l)
        exact ⟨star a, by rw [← ha, star_compat σ jR h hiso (bb l) (hli.ne_zero l)]⟩)
    choose a ha using hcoord
    have hr' : jR (∑ k, a k • bb k) = LinearMap.adjoint Θ (e i) := by
      rw [← hc, hf, Fintype.linearCombination_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.map_smulₛₗ, ha]
    rw [← hr']
    exact Submodule.subset_span ⟨_, ⟨e i, hr'.symm⟩, rfl⟩
  rintro _ ⟨v, rfl⟩
  have hv : v ∈ Submodule.span ℂ (Set.range e) := by rw [hspan]; trivial
  refine Submodule.span_induction (p := fun v _ => LinearMap.adjoint Θ v ∈
      Submodule.span ℂ (jR '' ((LinearMap.range (LinearMap.adjoint Θ)).comap jR : Set F))) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩; exact hrat i
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx
end Formalism.IndefR.Rat
