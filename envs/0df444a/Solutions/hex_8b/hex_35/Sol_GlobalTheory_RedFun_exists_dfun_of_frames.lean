-- Prove2me | solution 1 for GlobalTheory.RedFun.exists_dfun_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:17:32.646189+00:00
-- url     : https://prove2.me/submissions/0389a18b-22af-46bc-84dd-5a1e384e9a7b

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames
import Theorems.hex_02.hex_e2.Thm_GlobalTheory_RedFun_vc_const_smul
import Theorems.hex_c0.hex_3f.Thm_GlobalTheory_RedFun_frame_span_top
import Theorems.hex_61.hex_a0.Thm_GlobalTheory_RedFun_frame_map_span
import Theorems.hex_08.hex_ba.Thm_GlobalTheory_RedFun_baseChange_Phi
import Theorems.hex_cc.hex_7d.Thm_GlobalTheory_RedFun_baseChange_Act
import Theorems.hex_b4.hex_39.Thm_GlobalTheory_RedFun_IsFrames_exists_mod
import Theorems.hex_56.hex_4a.Thm_GlobalTheory_RedFun_IsFrames_unit_ne
import Theorems.hex_82.hex_c6.Thm_GlobalTheory_RedFun_Act_chr_one
import Theorems.hex_c7.hex_e5.Thm_P2M_GlobalTheory_RedFun_IsFrames___bijective_7381da6a6f68
import Theorems.hex_18.hex_64.Thm_GlobalTheory_RedFun_IsFrames_exists_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_bb.hex_ab.Thm_GlobalTheory_RedFun_redT_tmul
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
attribute [local simp] GlobalTheory.RedFun.redT_tmul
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
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
namespace GlobalTheory.RedFun
theorem _root_.solution {k G : Type} [Field k] [Group G] {Rk : Type} [CommRing Rk] [Algebra k Rk] {l n : ℕ}
    [NeZero n] (R : RingPG k l) (κ : k⸨X⸩ →+* Rk) (φ : Rk →ₐ[k] Rk) (a : G → (Rk →ₐ[k] Rk)) (g₀ : G)
    (ε : ZMod n → Rk) (Obj : Ob k G → Prop)
    (β : ∀ A : Ob k G, ZMod n → (Vc k A.m →+ Rk ⊗[k] (Fin A.m → k))) (H : IsFrames R κ φ a g₀ ε Obj β) :
    ∃ F : DFun R n G, F.Obj = Obj ∧
      (∀ A, Obj A → ∀ i x, β A i ((F.D A).φ i x) = Phi φ A.m (β A (i - 1) x)) ∧
      (∀ A, Obj A → ∀ i x, β A i ((F.D A).γ i x) = Act a A g₀ (β A i x)) ∧
      (∀ A B f, Obj A → Obj B → IsHom A B f → ∀ i x, β B i (F.map A B f i x) = f.baseChange Rk (β A i x)) ∧
      ∀ i, β (chr 1) i (F.unit i) = ε i ⊗ₜ[k] (fun _ => 1) := by
  classical
  have hD : ∀ A : Ob k G, ∃ D : ModPG R n (Vc k A.m), Obj A →
      (∀ i x, β A i (D.φ i x) = Phi φ A.m (β A (i - 1) x)) ∧ ∀ i x, β A i (D.γ i x) = Act a A g₀ (β A i x) := by
    intro A
    by_cases hA : Obj A
    · obtain ⟨D, h⟩ := H.exists_mod A hA
      exact ⟨D, fun _ => h⟩
    · exact ⟨Inh.powMod R H.γ_bijective n A.m, fun h => (hA h).elim⟩
  choose D hD using hD
  choose M hM using H.exists_map
  choose u hu using H.unit
  have inj : ∀ A, Obj A → ∀ i, Function.Injective (β A i) := fun A hA i => (H.frame A hA i).1
  have hid : ∀ A : Ob k G, IsHom A A LinearMap.id := fun _ _ _ => rfl
  refine ⟨{ Obj := Obj, obj_sub := H.obj_sub, obj_quot := H.obj_quot, obj_sum := H.obj_sum,
            obj_one := H.obj_one, D := D, map := M, unit := u,
            map_φ := fun A B f hA hB hf i x => inj B hB i ?_
            map_γ := fun A B f hA hB hf i x => inj B hB i ?_
            map_id := fun A hA i => LinearMap.ext fun x => inj A hA i ?_
            map_comp := fun A B C f g hA hB hC hf hg i => LinearMap.ext fun x => inj C hC i ?_
            map_add := fun A B f g hA hB hf hg i x => inj B hB i ?_
            map_smul := fun A B f c hA hB hf i x => inj B hB i ?_
            map_inj := fun A B f hA hB hf hi i x y e => inj A hA i ?_
            map_surj := fun A B f hA hB hf hs i => ?_
            unit_ne := fun i h => H.unit_ne i ?_
            unit_φ := fun i => inj _ H.obj_one i ?_
            unit_γ := fun i => inj _ H.obj_one i ?_
            fix := fun A hA x hφ hγ => ?_ },
    rfl, fun A hA => (hD A hA).1, fun A hA => (hD A hA).2, fun A B f hA hB hf i => hM A B f i hA hB hf, hu⟩
  · rw [hM A B f i hA hB hf, (hD A hA).1, (hD B hB).1, hM A B f _ hA hB hf, baseChange_Phi]
  · rw [hM A B f i hA hB hf, (hD A hA).2, (hD B hB).2, hM A B f _ hA hB hf, baseChange_Act hf]
  · rw [hM A A _ i hA hA (hid A), LinearMap.baseChange_id]; rfl
  · have hgf : IsHom A C (g ∘ₗ f) := fun s y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, hg]
    rw [hM A C _ i hA hC hgf, LinearMap.comp_apply, hM B C g i hB hC hg, hM A B f i hA hB hf,
      LinearMap.baseChange_comp]; rfl
  · have hfg : IsHom A B (f + g) := fun s y => by
      rw [LinearMap.add_apply, LinearMap.add_apply, hf, hg, map_add]
    rw [hM A B _ i hA hB hfg, map_add, hM A B f i hA hB hf, hM A B g i hA hB hg, LinearMap.baseChange_add]; rfl
  · have hcf : IsHom A B (c • f) := fun s y => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, map_smul]
    rw [hM A B _ i hA hB hcf, vc_const_smul c (M A B f i x), (H.frame B hB i).2.1, H.κ_k,
      hM A B f i hA hB hf, LinearMap.baseChange_smul, algebraMap_smul]; rfl
  · have hb : Function.Injective (f.baseChange Rk) := Module.Flat.lTensor_preserves_injective_linearMap f hi
    apply hb
    rw [← hM A B f i hA hB hf, ← hM A B f i hA hB hf, e]
  · rw [← LinearMap.range_eq_top, ← Submodule.span_eq (LinearMap.range (M A B f i))]
    refine frame_span_top (H.ε_idem i) (H.ε_ne i) (H.frame B hB i) _ fun t => ?_
    obtain ⟨t, rfl⟩ := hs t
    exact frame_map_span (β A i) (β B i) (f.baseChange Rk).toAddMonoidHom id
      (fun c y => map_smul (f.baseChange Rk) _ _) (M A B f i) (hM A B f i hA hB hf) ((H.frame A hA i).2.2.2 t)
  · rw [← hu, h, map_zero]
  · rw [(hD _ H.obj_one).1, hu, hu, Phi_tmul, H.ε_φ]
  · rw [(hD _ H.obj_one).2, hu, Act_chr_one, H.ε_γ]
  · have he : ∀ i, β A i (x i) = ε i • ∑ j, β A j (x j) := by
      intro i
      rw [Finset.smul_sum, Finset.sum_eq_single i, (H.frame A hA i).2.2.1]
      · intro j _ hj
        rw [← (H.frame A hA j).2.2.1, smul_smul, H.ε_orth i j hj.symm, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    obtain ⟨t, ht, hfix⟩ := H.fix A hA (∑ j, β A j (x j)) (by
        rw [map_sum, ← Equiv.sum_comp (Equiv.subRight (1 : ZMod n))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Equiv.subRight_apply, ← (hD A hA).1, hφ]) (by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hD A hA).2, hγ]) (fun i => ⟨x i, he i⟩)
    let f : (Fin 1 → k) →ₗ[k] (Fin A.m → k) := (LinearMap.proj 0 : (Fin 1 → k) →ₗ[k] k).smulRight t
    have hf : IsHom (chr 1) A f := fun g y => by
      change (((1 : G →* kˣ) g : k) • y) 0 • t = A.ρ g (y 0 • t)
      rw [map_smul, hfix]; simp
    refine ⟨f, hf, fun i => inj A hA i ?_⟩
    rw [hM _ A f i H.obj_one hA hf, hu, he, ht, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
    congr 1
    change (1 : k) • t = t
    exact one_smul _ _
end GlobalTheory.RedFun
