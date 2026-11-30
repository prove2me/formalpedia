-- Prove2me | solution 1 for GlobalTheory.KRep.few_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:58:58.564475+00:00
-- url     : https://prove2.me/submissions/c4c5474d-933f-4ceb-b332-c28497c89526

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorsOfCardHomResidueFieldLeStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompatibleGeneratorsTowerLocalRingStatement
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChainLeIInfSupPowSmulTopOfPrecompleteStatement
import Definitions.hex_a9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionModuleExtendingResidueMapsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftExactFunctorRepresentableTorsionModulesStatement
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionLeftExactFunctorKernelSquareMatrix
import Theorems.hex_c2.hex_2e.Thm_GlobalTheory_KRep_mem_sol
import Theorems.hex_7c.hex_30.Thm_GlobalTheory_KRep_lin_eq_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_23.hex_85.Thm_GlobalTheory_T_exists_generators_of_card_hom_residueField_le
import Theorems.hex_3c.hex_24.Thm_GlobalTheory_T_exists_torsion_module_extending_residue_maps
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
open IsLocalRing CategoryTheory GlobalTheory.SelFun Formalism.MainNotions.BlochKatoReduction
open GlobalTheory GlobalTheory.KRep
variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
namespace GlobalTheory.KRep
theorem _root_.solution [IsNoetherianRing Λ] [Finite (ResidueField Λ)] (F : ModuleCat.{0} Λ ⥤ ModuleCat.{0} Λ)
    (hobs : ∀ (K B B'' : ModuleCat.{0} Λ), IsSimpleModule Λ K → Tors Λ B → ∀ (f : K ⟶ B) (g : B ⟶ B''),
      Function.Injective f.hom → Function.Exact f.hom g.hom → Function.Surjective g.hom →
      Finite (F.obj K) ∧ Finite (F.obj B'' ⧸ LinearMap.range (F.map g).hom) ∧
        Nat.card (F.obj B'' ⧸ LinearMap.range (F.map g).hom) ≤ Nat.card (F.obj K))
    (hK : IsSimpleModule Λ (ResidueField Λ)) (hKm : ∀ r ∈ maximalIdeal Λ, ∀ y : ResidueField Λ, r • y = 0)
    {a : ℕ} (N : Submodule Λ (Fin a → Λ)) (hN : ∀ c ∈ N, ∀ i, c i ∈ maximalIdeal Λ)
    (e : ∀ B : ModuleCat.{0} Λ, Tors Λ B → (↥(sol N B) ≃ₗ[Λ] F.obj B))
    (he : ∀ (B B' : ModuleCat.{0} Λ) (hB : Tors Λ B) (hB' : Tors Λ B') (f : B ⟶ B') (x : sol N B) (x' : sol N B'),
        (∀ c, x'.1 c = f.hom (x.1 c)) → e B' hB' x' = (F.map f).hom (e B hB x)) :
    ∃ v : Fin a → N, Submodule.span Λ (Set.range v) = ⊤ := by
  classical
  obtain ⟨B, f, hBt, hf, hext⟩ := GlobalTheory.T.exists_torsion_module_extending_residue_maps Λ (Fin a → Λ) N
  let K : ModuleCat.{0} Λ := ModuleCat.of Λ (ResidueField Λ)
  let B'' : ModuleCat.{0} Λ := ModuleCat.of Λ (B ⧸ LinearMap.range f)
  let fK : K ⟶ B := ModuleCat.ofHom f
  let g : B ⟶ B'' := ModuleCat.ofHom (LinearMap.range f).mkQ
  have hB'' : Tors Λ B'' := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨n, hn⟩ := hBt z
    refine ⟨n, fun r hr => ?_⟩
    show r • Submodule.Quotient.mk (p := LinearMap.range f) z = 0
    rw [← Submodule.Quotient.mk_smul, hn r hr, Submodule.Quotient.mk_zero]
  have hex : Function.Exact fK.hom g.hom := LinearMap.exact_map_mkQ_range f
  obtain ⟨_, hfinQ, hcard⟩ := hobs K B B'' hK hBt fK g hf hex (Submodule.mkQ_surjective _)
  choose u hu using hext
  have hsolB'' : ∀ φ : N →ₗ[Λ] ResidueField Λ, (fun i => g.hom (u φ (Pi.single i 1))) ∈ sol N B'' := by
    intro φ
    rw [mem_sol]
    intro c hc
    show ∑ i, c i • g.hom (u φ (Pi.single i 1)) = 0
    have h1 := lin_eq_sum (g.hom ∘ₗ u φ) c
    have h2 := LinearMap.congr_fun (hu φ) ⟨c, hc⟩
    have h3 : u φ c = f (φ ⟨c, hc⟩) := h2
    have h4 : g.hom (f (φ ⟨c, hc⟩)) = 0 := hex.apply_apply_eq_zero _
    rw [LinearMap.comp_apply, h3, h4] at h1
    exact h1.symm
  let Ψ : (N →ₗ[Λ] ResidueField Λ) → F.obj B'' ⧸ LinearMap.range (F.map g).hom :=
    fun φ => Submodule.Quotient.mk (e B'' hB'' ⟨_, hsolB'' φ⟩)
  have hΨ : Function.Injective Ψ := by
    intro φ φ' h
    have h' := (Submodule.Quotient.eq _).mp h
    rw [← map_sub] at h'
    obtain ⟨w, hw⟩ := h'
    let y := (e B hBt).symm w
    have hy : ∀ c ∈ N, ∑ i, c i • y.1 i = 0 := mem_sol.mp y.2
    have hgy : (fun i => g.hom (y.1 i)) ∈ sol N B'' := by
      rw [mem_sol]
      intro c hc
      have : ∑ i, c i • g.hom (y.1 i) = g.hom (∑ i, c i • y.1 i) := by simp [map_sum, map_smul]
      rw [this, hy c hc, map_zero]
    have hnat := he B B'' hBt hB'' g y ⟨_, hgy⟩ (fun c => rfl)
    have hEq : (⟨_, hgy⟩ : sol N B'') = ⟨_, hsolB'' φ⟩ - ⟨_, hsolB'' φ'⟩ := by
      apply (e B'' hB'').injective
      rw [hnat, LinearEquiv.apply_symm_apply, hw]
    have hz : ∀ i, ∃ z : ResidueField Λ, f z = u φ (Pi.single i 1) - u φ' (Pi.single i 1) - y.1 i := by
      intro i
      have hi : g.hom (y.1 i) = g.hom (u φ (Pi.single i 1)) - g.hom (u φ' (Pi.single i 1)) :=
        congrArg (fun s : sol N B'' => s.1 i) hEq
      have h0 : g.hom (u φ (Pi.single i 1) - u φ' (Pi.single i 1) - y.1 i) = 0 := by
        rw [map_sub, map_sub, hi, sub_self]
      exact (hex _).mp h0
    choose z hz using hz
    apply LinearMap.ext
    rintro ⟨c, hc⟩
    apply hf
    have e1 : ∀ ψ : N →ₗ[Λ] ResidueField Λ, f (ψ ⟨c, hc⟩) = ∑ i, c i • u ψ (Pi.single i 1) := by
      intro ψ
      rw [← lin_eq_sum]
      exact (LinearMap.congr_fun (hu ψ) ⟨c, hc⟩).symm
    have e2 : ∑ i, c i • f (z i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← map_smul, hKm _ (hN c hc i), map_zero]
    have e3 : ∀ i, u φ (Pi.single i 1) = f (z i) + u φ' (Pi.single i 1) + y.1 i := fun i => by
      rw [hz i]; abel
    show f (φ ⟨c, hc⟩) = f (φ' ⟨c, hc⟩)
    rw [e1 φ, e1 φ']
    simp only [e3, smul_add, Finset.sum_add_distrib, e2, hy c hc, zero_add, add_zero]
  have hle1 : Nat.card (N →ₗ[Λ] ResidueField Λ) ≤ Nat.card (F.obj B'' ⧸ LinearMap.range (F.map g).hom) := by
    have := hfinQ
    exact Nat.card_le_card_of_injective Ψ hΨ
  have hKt : Tors Λ K := fun y => ⟨1, fun r hr => by rw [pow_one] at hr; exact hKm r hr y⟩
  have hle2 : Nat.card (F.obj K) ≤ Nat.card (ResidueField Λ) ^ a := by
    rw [← Nat.card_congr (e K hKt).toEquiv]
    calc Nat.card (sol N K) ≤ Nat.card (Fin a → ResidueField Λ) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = Nat.card (ResidueField Λ) ^ a := by
          rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin a), Fintype.card_fin]
  exact GlobalTheory.T.exists_generators_of_card_hom_residueField_le Λ N a (hle1.trans (hcard.trans hle2))
end GlobalTheory.KRep
