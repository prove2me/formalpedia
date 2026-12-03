-- Prove2me | solution 1 for Formalism.L2.DIV.cut_tensorUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:34:58.25291+00:00
-- url     : https://prove2.me/submissions/462de11d-4ee9-45e5-b562-bf3769bee744

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Theorems.hex_b2.hex_52.Thm_Formalism_L2_DIV_span_inf_ker_of_flat
import Theorems.hex_38.hex_aa.Thm_Formalism_L2_DIV_liftBaseChange_injective_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open TensorProduct Formalism.BasicNotions.Rows
set_option linter.style.haveILetI false
namespace Formalism.L2.DIV
theorem _root_.solution {O : Type} [CommRing O] [IsDedekindDomain O] {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (ι : O →+* 𝓞 K) (hι : Function.Injective ι) {φ : O →+* ℂ} (hφ : ∀ a, φ a = σ (ι a))
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : OLat O φ W) (hF : OForm M)
    (e : W →ₗ[ℂ] W) (he : e ∘ₗ e = e) {N : ℕ} (hN : N ≠ 0)
    (hA : ∀ x ∈ M.carrier, (N : ℂ) • e x ∈ M.carrier) (x : W) :
    (∃ (s : Finset W) (c : W → 𝓞 K), (s : Set W) ⊆ M.carrier ∩ Set.range e ∧ x = ∑ y ∈ s, σ (c y) • y) ↔
      ((∃ c : W → 𝓞 K, x = ∑ v ∈ M.gen, σ (c v) • v) ∧ x ∈ Set.range e) := by
  classical
  letI : Algebra O ℂ := φ.toAlgebra
  letI : Module O W := Module.compHom W φ
  haveI : IsScalarTower O ℂ W := ⟨fun a b w => mul_smul (φ a) b w⟩
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Module (𝓞 K) W := Module.compHom W (σ.comp (algebraMap (𝓞 K) K))
  haveI : IsScalarTower (𝓞 K) ℂ W := ⟨fun a b w => mul_smul (σ (a : K)) b w⟩
  letI : Algebra O (𝓞 K) := ι.toAlgebra
  have hsm : ∀ (a : O) (b : 𝓞 K), σ (((a • b : 𝓞 K)) : K) = φ a * σ (b : K) := by
    intro a b
    show σ (((ι a * b : 𝓞 K)) : K) = φ a * σ (b : K)
    rw [hφ]; push_cast; rw [map_mul]
  haveI : IsScalarTower O (𝓞 K) W := ⟨fun a b w => by
    show σ (((a • b : 𝓞 K)) : K) • w = φ a • (σ (b : K) • w)
    rw [hsm, mul_smul]⟩
  haveI : IsScalarTower O (𝓞 K) ℂ := ⟨fun a b c => by
    show σ (((a • b : 𝓞 K)) : K) * c = φ a * (σ (b : K) * c)
    rw [hsm, mul_assoc]⟩
  haveI : Module.IsTorsionFree O (𝓞 K) := (Module.isTorsionFree_iff_algebraMap_injective).2 hι
  have hφi : Function.Injective φ := by
    intro a b hab
    rw [hφ, hφ] at hab
    apply hι
    exact RingOfIntegers.ext (σ.injective hab)
  set M' : Submodule O W := Submodule.span O (M.gen : Set W) with hM'
  haveI : Module.IsTorsionFree O M' := ⟨fun r hr m1 m2 h => by
    have hr0 : r ≠ 0 := hr.ne_zero
    have h0 : φ r ≠ 0 := by
      intro h0; apply hr0; apply hφi; rw [h0, map_zero]
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    exact smul_right_injective W h0 h'⟩
  have hC : Function.Injective (M'.subtype.liftBaseChange ℂ) := hF
  have hR : Function.Injective (algebraMap (𝓞 K) ℂ) := fun a b hab =>
    RingOfIntegers.ext (σ.injective hab)
  have hinj := liftBaseChange_injective_of M' hC hR

  have hcar : ∀ y, y ∈ M.carrier ↔ y ∈ M' := by
    intro y
    rw [hM', Submodule.mem_span_finset]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun v => if v ∈ M.gen then c v else 0, ?_, ?_⟩
      · intro v hv
        by_contra h
        exact hv (if_neg h)
      · refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only
        rw [if_pos hv]; rfl
    · rintro ⟨c, -, rfl⟩
      exact ⟨c, rfl⟩
  let p : W →ₗ[ℂ] W := (N : ℂ) • (LinearMap.id - e)
  have hp : ∀ y ∈ M', p.restrictScalars (𝓞 K) y ∈ M' := by
    intro y hy
    have h1 : (N : ℂ) • y ∈ M' := by
      have : (N : O) • y = (N : ℂ) • y := by
        show φ (N : O) • y = _
        rw [map_natCast]
      rw [← this]; exact M'.smul_mem _ hy
    have h2 : (N : ℂ) • e y ∈ M' := (hcar _).1 (hA y ((hcar y).2 hy))
    show (N : ℂ) • (y - e y) ∈ M'
    rw [smul_sub]
    exact M'.sub_mem h1 h2
  have hmain := span_inf_ker_of_flat M' hinj (p.restrictScalars (𝓞 K)) hp
  have hker : ∀ y, p y = 0 ↔ y ∈ Set.range e := by
    intro y
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    constructor
    · intro h
      have h' : (N : ℂ) • (y - e y) = 0 := h
      rw [smul_eq_zero] at h'
      rcases h' with h' | h'
      · exact absurd h' hN'
      · exact ⟨y, (sub_eq_zero.1 h').symm⟩
    · rintro ⟨z, rfl⟩
      show (N : ℂ) • (e z - e (e z)) = 0
      have : e (e z) = e z := by
        have := congrArg (fun f : W →ₗ[ℂ] W => f z) he
        simpa using this
      rw [this, sub_self, smul_zero]
  have hL : x ∈ Submodule.span (𝓞 K) ((M' ⊓ LinearMap.ker ((p.restrictScalars (𝓞 K)).restrictScalars O) :
      Submodule O W) : Set W) ↔
      ∃ (s : Finset W) (c : W → 𝓞 K), (s : Set W) ⊆ M.carrier ∩ Set.range e ∧ x = ∑ y ∈ s, σ (c y) • y := by
    rw [Submodule.mem_span_iff_exists_finset_subset]
    constructor
    · rintro ⟨c, s, hs, -, rfl⟩
      refine ⟨s, c, fun y hy => ⟨(hcar y).2 (hs hy).1, (hker y).1 (hs hy).2⟩, rfl⟩
    · rintro ⟨s, c, hs, rfl⟩
      refine ⟨fun y => if y ∈ s then c y else 0, s, fun y hy => ⟨(hcar y).1 (hs hy).1, (hker y).2 (hs hy).2⟩,
        ?_, ?_⟩
      · intro v hv
        by_contra h
        exact hv (if_neg h)
      · refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only
        rw [if_pos hv]; rfl
  have hRt : x ∈ Submodule.span (𝓞 K) (M' : Set W) ↔ ∃ c : W → 𝓞 K, x = ∑ v ∈ M.gen, σ (c v) • v := by
    rw [hM', Submodule.span_span_of_tower, Submodule.mem_span_finset]
    constructor
    · rintro ⟨c, -, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      refine ⟨fun v => if v ∈ M.gen then c v else 0, ?_, ?_⟩
      · intro v hv
        by_contra h
        exact hv (if_neg h)
      · refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only
        rw [if_pos hv]; rfl
  rw [← hL, hmain, Submodule.mem_inf, hRt]
  exact and_congr Iff.rfl (hker x)
end Formalism.L2.DIV
