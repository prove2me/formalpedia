-- Prove2me | solution 1 for GlobalTheory.LeviBlockCharacter.prod_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:19:26.653243+00:00
-- url     : https://prove2.me/submissions/51651cf5-13de-48d5-8312-590f7d14c4ff

import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_58.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterResidueFieldsEqProdGenericShift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviBlockCharacter
namespace GlobalTheory.LeviBlockCharacter
theorem _root_.solution {ι : Type} (k : ι → Type) [∀ i, CommRing (k i)] {S : Type} [CommRing S]
    (Pg : Finset ι) (p p' : ∀ i, S →+* k i) (χ : S → ℂ) (ψ : ∀ i, AddChar (k i) ℂ)
    (hψ : ∀ i ∈ Pg, ∀ χ' : AddChar (k i) ℂ, ∃ a, ∀ x, χ' x = ψ i (a * x))
    (hadd : ∀ s t, χ (s + t) = χ s * χ t)
    (hker : ∀ s, (∀ i ∈ Pg, p i s = 0 ∧ p' i s = 0) → χ s = 1)
    (hsurj : ∀ u u' : ∀ i, k i, ∃ s, ∀ i ∈ Pg, p i s = u i ∧ p' i s = u' i)
    (hposition : ∀ i ∈ Pg, (∃ s, (∀ j ∈ Pg, (j ≠ i → p j s = 0) ∧ p' j s = 0) ∧ χ s ≠ 1) ∧
      ∃ s, (∀ j ∈ Pg, p j s = 0 ∧ (j ≠ i → p' j s = 0)) ∧ χ s ≠ 1) :
    ∃ a₁ a₂ : ∀ i, k i, (∀ i ∈ Pg, a₁ i ≠ 0 ∧ a₂ i ≠ 0) ∧
      ∀ s, χ s = ∏ i ∈ Pg, ψ i (a₁ i * p i s + a₂ i * p' i s) := by
  classical
  have h0 : χ 0 = 1 := hker 0 (fun i _ => ⟨map_zero _, map_zero _⟩)
  have hdep : ∀ s t, (∀ i ∈ Pg, p i s = p i t ∧ p' i s = p' i t) → χ s = χ t := by
    intro s t h
    have h1 : χ (s - t) = 1 := hker _ (fun i hi => by
      rw [map_sub, map_sub, (h i hi).1, (h i hi).2, sub_self, sub_self]; exact ⟨rfl, rfl⟩)
    have h2 := hadd t (s - t)
    rw [h1, mul_one, add_sub_cancel] at h2
    exact h2
  choose σ hσ using hsurj
  have hsum : ∀ (A : Finset ι) (f : ι → S), χ (∑ i ∈ A, f i) = ∏ i ∈ A, χ (f i) := by
    intro A f
    induction A using Finset.induction_on with
    | empty => simpa using h0
    | insert a A ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]
  let c₁ : ∀ i, AddChar (k i) ℂ := fun i =>
    { toFun := fun x => χ (σ (Pi.single i x) 0)
      map_zero_eq_one' := hker _ (fun j hj => by
        rw [(hσ _ _ j hj).1, (hσ _ _ j hj).2]; simp)
      map_add_eq_mul' := fun x y => by
        rw [← hadd]
        refine hdep _ _ (fun j hj => ?_)
        rw [map_add, map_add, (hσ _ _ j hj).1, (hσ _ _ j hj).2, (hσ _ _ j hj).1, (hσ _ _ j hj).2,
          (hσ _ _ j hj).1, (hσ _ _ j hj).2, Pi.single_add]
        simp }
  let c₂ : ∀ i, AddChar (k i) ℂ := fun i =>
    { toFun := fun x => χ (σ 0 (Pi.single i x))
      map_zero_eq_one' := hker _ (fun j hj => by
        rw [(hσ _ _ j hj).1, (hσ _ _ j hj).2]; simp)
      map_add_eq_mul' := fun x y => by
        rw [← hadd]
        refine hdep _ _ (fun j hj => ?_)
        rw [map_add, map_add, (hσ _ _ j hj).1, (hσ _ _ j hj).2, (hσ _ _ j hj).1, (hσ _ _ j hj).2,
          (hσ _ _ j hj).1, (hσ _ _ j hj).2, Pi.single_add]
        simp }
  have hc₁ : ∀ i x, c₁ i x = χ (σ (Pi.single i x) 0) := fun _ _ => rfl
  have hc₂ : ∀ i x, c₂ i x = χ (σ 0 (Pi.single i x)) := fun _ _ => rfl
  have e₁ : ∀ i, ∃ a : k i, i ∈ Pg → ∀ x, c₁ i x = ψ i (a * x) := fun i => by
    by_cases hi : i ∈ Pg
    · obtain ⟨a, ha⟩ := hψ i hi (c₁ i); exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hi⟩
  have e₂ : ∀ i, ∃ a : k i, i ∈ Pg → ∀ x, c₂ i x = ψ i (a * x) := fun i => by
    by_cases hi : i ∈ Pg
    · obtain ⟨a, ha⟩ := hψ i hi (c₂ i); exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose a₁ ha₁ using e₁
  choose a₂ ha₂ using e₂
  refine ⟨a₁, a₂, fun i hi => ⟨fun h => ?_, fun h => ?_⟩, fun s => ?_⟩
  · obtain ⟨s, hs, hne⟩ := (hposition i hi).1
    apply hne
    have h1 := ha₁ i hi (p i s)
    rw [h, zero_mul, AddChar.map_zero_eq_one, hc₁] at h1
    rw [← h1]
    refine hdep _ _ (fun j hj => ?_)
    rw [(hσ _ _ j hj).1, (hσ _ _ j hj).2]
    refine ⟨?_, (hs j hj).2⟩
    by_cases hji : j = i
    · subst hji; simp
    · rw [(hs j hj).1 hji, Pi.single_eq_of_ne hji]
  · obtain ⟨s, hs, hne⟩ := (hposition i hi).2
    apply hne
    have h1 := ha₂ i hi (p' i s)
    rw [h, zero_mul, AddChar.map_zero_eq_one, hc₂] at h1
    rw [← h1]
    refine hdep _ _ (fun j hj => ?_)
    rw [(hσ _ _ j hj).1, (hσ _ _ j hj).2]
    refine ⟨(hs j hj).1, ?_⟩
    by_cases hji : j = i
    · subst hji; simp
    · rw [(hs j hj).2 hji, Pi.single_eq_of_ne hji]
  · have h1 : χ s = χ (∑ i ∈ Pg, (σ (Pi.single i (p i s)) 0 + σ 0 (Pi.single i (p' i s)))) := by
      refine hdep _ _ (fun j hj => ?_)
      simp only [map_sum, map_add, (hσ _ _ j hj).1, (hσ _ _ j hj).2, Pi.zero_apply, add_zero,
        zero_add]
      constructor
      · rw [Finset.sum_eq_single j (fun b _ hb => Pi.single_eq_of_ne (Ne.symm hb) _)
          (fun h => absurd hj h), Pi.single_eq_same]
      · rw [Finset.sum_eq_single j (fun b _ hb => Pi.single_eq_of_ne (Ne.symm hb) _)
          (fun h => absurd hj h), Pi.single_eq_same]
    rw [h1, hsum]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [hadd, ← hc₁, ← hc₂, ha₁ i hi, ha₂ i hi, AddChar.map_add_eq_mul]
end GlobalTheory.LeviBlockCharacter
