-- Prove2me | solution 1 for GlobalTheory.GLp.Supp.label_of_mapsToProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:23:11.598956+00:00
-- url     : https://prove2.me/submissions/9a12c7b8-804f-4e38-9ffe-b562c59340a4

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLaws
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Theorems.hex_71.hex_a0.Thm_GlobalTheory_GLp_Supp_repK_red
import Theorems.hex_8d.hex_74.Thm_GlobalTheory_GLp_Supp_repK_alg
import Theorems.hex_0b.hex_43.Thm_GlobalTheory_GLp_Supp_parZ_apply
import Theorems.hex_44.hex_37.Thm_GlobalTheory_GLp_Supp_red_parZ
import Theorems.hex_91.hex_d7.Thm_GlobalTheory_GLp_Supp_exists_dual_right
import Theorems.hex_b7.hex_df.Thm_GlobalTheory_GLp_Supp_exists_dual_left
import Theorems.hex_6e.hex_27.Thm_GlobalTheory_GLp_Supp_hasLab_of_eqv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_95.hex_0d.Thm_GlobalTheory_GLm_Cell_entN_br
import Theorems.hex_dd.hex_40.Thm_GlobalTheory_GLm_Cell_entN_tl
import Theorems.hex_d6.hex_0d.Thm_GlobalTheory_GLm_HcAssoc_entN_br
import Theorems.hex_67.hex_0a.Thm_GlobalTheory_GLm_HcAssoc_entN_tl
import Theorems.hex_ec.hex_6d.Thm_GlobalTheory_GLp_Model_padicIntGL_smul_mem_principalCongruenceFixed
import Theorems.hex_5d.hex_fa.Thm_GlobalTheory_GLp_OneLabel_inc_val
import Theorems.hex_4b.hex_af.Thm_GlobalTheory_GLp_ParInd_det_inc
import Theorems.hex_10.hex_73.Thm_GlobalTheory_GLp_ParInd_entN_br
import Theorems.hex_fc.hex_f1.Thm_GlobalTheory_GLp_ParInd_entN_tl
import Theorems.hex_16.hex_7a.Thm_GlobalTheory_GLp_ParInd_exists_blocks
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_GLp_ParInd_inc_val
import Theorems.hex_58.hex_69.Thm_GlobalTheory_GLp_exists_upper_mul_inc
import Theorems.hex_ca.hex_b4.Thm_GlobalTheory_GLp_padicIntGL_smul_mem_principalCongruenceFixed
import Theorems.hex_2f.hex_66.Thm_GlobalTheory_GLq_Opp_eN_left
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_GLq_Opp_ser_vanish
import Theorems.hex_6e.hex_4d.Thm_GlobalTheory_SerSys_Loc_det_inc
import Theorems.hex_79.hex_27.Thm_GlobalTheory_T_harishChandraSeriesCentralIdempotent_laws
import Theorems.hex_d8.hex_d0.Thm_GlobalTheory_T_label_unique_of_irreducible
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Supp
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ} {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.GLp.Supp
theorem _root_.solution (L : LabelDatum g) (h5 : 5 ≤ g) (hG : Green) {n : ℕ}
    (π : Representation ℂ (GL (Fin n) ℚ_[g]) V) (σ : Representation ℂ (GL (Fin a) ℚ_[g]) W)
    (ρ : Representation ℂ (GL (Fin b) ℚ_[g]) W') (hπ : IsIrrRep π) (hM : MapsToProd π σ ρ) (F : (ZMod g)[X])
    (hF : HasLab L π F) : ∃ f₁ f₂, HasLab L σ f₁ ∧ HasLab L ρ f₂ ∧ F = f₁ * f₂ := by
  obtain ⟨rfl, ν₁, ν₂, Λ, h1, h2, h0, hΛ⟩ := hM

  have hint : ∀ x B y v, Λ (π (inc g _ (parZ x B y)) v) =
      TensorProduct.map (σ (inc g a x)) (ρ (inc g b y)) (Λ v) := by
    intro x B y v
    rw [hΛ _ (inc g a x) (inc g b y), ParInd.det_inc, ParInd.det_inc, h1, h2, one_mul, Units.val_one, one_smul]
    · intro i j hj hi
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rw [ParInd.inc_val, Matrix.map_apply, parZ_apply]
      rcases i with i | i
      · have := i.2
        simp at hi
        omega
      rcases j with j | j
      · simp
      · simp at hj
    · intro i j
      rw [ParInd.entN_tl, ParInd.inc_val, ParInd.inc_val, Matrix.map_apply, Matrix.map_apply]
      exact congrArg _ (parZ_apply x B y (.inl i) (.inl j)).symm
    · intro i j
      rw [ParInd.entN_br, ParInd.inc_val, ParInd.inc_val, Matrix.map_apply, Matrix.map_apply]
      exact congrArg _ (parZ_apply x B y (.inr i) (.inr j)).symm

  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ fixK1 π, Λ w ≠ 0 := by
    obtain ⟨v, hv, hne⟩ := hF
    have hv0 : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
    by_contra hcon
    push Not at hcon
    let U : Submodule ℂ V := ⨅ h : GL (Fin (a + b)) ℚ_[g], LinearMap.ker (Λ ∘ₗ π h)
    have hU : ∀ w, w ∈ U ↔ ∀ h, Λ (π h w) = 0 := by
      intro w; simp [U, Submodule.mem_iInf]
    have hvU : v ∈ U := by
      rw [hU]
      intro h
      obtain ⟨p, k, hp, rfl⟩ := GlobalTheory.GLp.exists_upper_mul_inc g _ h
      have hp' : ∀ i j : Fin (a + b), (j : ℕ) < a → a ≤ (i : ℕ) → p.val i j = 0 :=
        fun i j hj hi => hp i j (by rw [Fin.lt_def]; omega)
      obtain ⟨x, y, hx, hy⟩ := ParInd.exists_blocks p hp'
      rw [map_mul, Module.End.mul_apply, hΛ p x y hp' hx hy, hcon _ (padicIntGL_smul_mem_principalCongruenceFixed π hv k), map_zero, smul_zero]
    rcases hπ.2 U (fun x w hw => by
      rw [hU] at hw ⊢
      intro h
      rw [← Module.End.mul_apply, ← map_mul]; exact hw _) with h | h
    · rw [h] at hvU; exact hv0 (by simpa using hvU)
    · apply h0
      ext w
      have : w ∈ U := by rw [h]; trivial
      simpa using (hU w).1 this 1
  let T : fixK1 π →ₗ[ℂ] W ⊗[ℂ] W' := Λ ∘ₗ (fixK1 π).subtype
  have hT : ∀ x (B : Matrix (Fin a) (Fin b) ℤ_[g]) y u,
      T (repK π (par finSumFinEquiv (red g a x) (B.map (PadicInt.toZMod (p := g))) (red g b y)) u) =
      TensorProduct.map (σ (inc g a x)) (ρ (inc g b y)) (T u) := fun x B y u => by
    rw [← red_parZ]
    exact (congrArg Λ (repK_red π _ u)).trans (hint x B y u)
  have hN : ∀ u, T ((repK π).asAlgebraHom (eN g finSumFinEquiv) u) = T u := eN_left _ _ T fun B => by
    have hs := ZMod.ringHom_surjective (PadicInt.toZMod (p := g))
    have e : (B.map (Function.surjInv hs)).map (PadicInt.toZMod (p := g)) = B := by
      ext i j; exact Function.surjInv_eq hs _
    ext1 u
    have := hT 1 (B.map (Function.surjInv hs)) 1 u
    simpa [e, TensorProduct.map_one] using this
  have hsum : ∀ {m : ℕ} (i : Gn g m →* Gn g (a + b)) (u : fixK1 π), T u ≠ 0 →
      ∃ f, T ((repK π).asAlgebraHom (mapDomainAlgHom ℂ ℂ i (eSerC L m f)) u) ≠ 0 := by
    intro m i u hu
    obtain ⟨S, -, hS⟩ := (GlobalTheory.T.harishChandraSeriesCentralIdempotent_laws g L h5 hG m).2.2.2.2
    have e : u = ∑ f ∈ S, (repK π).asAlgebraHom (mapDomainAlgHom ℂ ℂ i (eSerC L m f)) u := by
      rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, hS, map_one, map_one, Module.End.one_apply]
    rw [e, map_sum] at hu
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    exact ⟨f, hf⟩
  obtain ⟨F', hF'⟩ := hsum (MonoidHom.id _) ⟨w, hw⟩ hw0
  have eid : mapDomainAlgHom ℂ ℂ (MonoidHom.id (Gn g (a + b))) (eSerC L _ F') = eSerC L _ F' := by
    simp
  rw [eid] at hF'
  obtain rfl : F = F' := GlobalTheory.T.label_unique_of_irreducible g L h5 hG _ V π hπ _ _ hF ⟨w, hw, fun h => hF' (by
    change Λ _ = 0
    rw [Submodule.subtype_apply, repK_alg, h, map_zero])⟩
  obtain ⟨f₂, hf₂⟩ := hsum (inB finSumFinEquiv) _ hF'
  obtain ⟨f₁, hf₁⟩ := hsum (inA finSumFinEquiv) _ hf₂
  refine ⟨f₁, f₂, ?_, ?_, ?_⟩
  · obtain ⟨P, hP, hP'⟩ := exists_dual_right _ hf₁
    refine hasLab_of_eqv L π σ (inA finSumFinEquiv) (P ∘ₗ T) (fun x u => ?_) f₁ _ hP
    have := hT x 0 1 u
    rw [map_one, map_one, map_one, Matrix.map_zero _ (map_zero _)] at this
    exact (congrArg P this).trans (hP' _ _)
  · obtain ⟨P, hP, hP'⟩ := exists_dual_left _ hf₂
    refine hasLab_of_eqv L π ρ (inB finSumFinEquiv) (P ∘ₗ T) (fun y u => ?_) f₂ _ hP
    have := hT 1 0 y u
    rw [map_one, map_one, map_one, Matrix.map_zero _ (map_zero _)] at this
    exact (congrArg P this).trans (hP' _ _)
  · by_contra h12
    apply hf₁
    rw [← hN, ← Module.End.mul_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      ← map_mul, ser_vanish L h5 hG _ F f₁ f₂ h12]
    simp
end GlobalTheory.GLp.Supp
