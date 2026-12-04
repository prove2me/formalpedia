-- Prove2me | solution 1 for GlobalTheory.AdaptedExists.exists_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:36:20.405413+00:00
-- url     : https://prove2.me/submissions/eee6dd0b-4865-4779-9195-a8c7e4e0e592

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
import Theorems.hex_fa.hex_8e.Thm_GlobalTheory_AdaptedExists_form_mulVec
import Theorems.hex_96.hex_85.Thm_GlobalTheory_AdaptedExists_gram_eq_zero
import Theorems.hex_06.hex_59.Thm_GlobalTheory_AdaptedExists_gram_swap
import Theorems.hex_5c.hex_74.Thm_GlobalTheory_AdaptedExists_exists_matrix_range
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
namespace GlobalTheory.AdaptedExists
theorem _root_.solution : ∀ (E : Type) [Field E] [StarRing E] (n m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (J : Matrix (Fin n) (Fin n) E) (T : Matrix (Fin n) κ E) (W W' : Submodule E (Fin n → E)), Jᴴ = J → J.det ≠ 0 → n = m + 2 * Fintype.card κ → LinearMap.range T.mulVecLin = W → Module.finrank E W = Fintype.card κ → Module.finrank E W' = Fintype.card κ → (∀ x ∈ W, ∀ y ∈ W, star x ⬝ᵥ (J *ᵥ y) = 0) → (∀ x ∈ W', ∀ y ∈ W', star x ⬝ᵥ (J *ᵥ y) = 0) → (∀ y ∈ W', (∀ x ∈ W, star x ⬝ᵥ (J *ᵥ y) = 0) → y = 0) → ∃ (T' : Matrix (Fin n) κ E) (B : Matrix (Fin n) (Fin m) E), LinearMap.range T'.mulVecLin = W' ∧ Tᴴ * J * T' = 1 ∧ (Bᴴ * J * B).det ≠ 0 ∧ ∀ z, z ∈ LinearMap.range B.mulVecLin ↔ ∀ t ∈ W ⊔ W', star t ⬝ᵥ (J *ᵥ z) = 0 := by
  intro E _ _ n m κ _ _ J T W W' hJ hd hn hT hW hW' iW iW' hnd
  have pair : ∀ {l : Type} [Fintype l] (M : Matrix (Fin n) l E) (u : l → E) (z : Fin n → E),
      star (M *ᵥ u) ⬝ᵥ (J *ᵥ z) = star u ⬝ᵥ ((Mᴴ * J) *ᵥ z) := fun M u z => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have zero : ∀ (M : Matrix (Fin n) κ E) (z : Fin n → E),
      (∀ x ∈ LinearMap.range M.mulVecLin, star x ⬝ᵥ (J *ᵥ z) = 0) ↔ (Mᴴ * J) *ᵥ z = 0 := fun M z => by
    refine ⟨fun h => funext fun s => ?_, ?_⟩
    · have := h _ ⟨Pi.single s 1, rfl⟩
      rw [mulVecLin_apply, pair] at this
      simpa [Pi.star_single] using this
    · rintro h _ ⟨u, rfl⟩
      rw [mulVecLin_apply, pair, h, dotProduct_zero]
  let g : W' →ₗ[E] κ → E := (Tᴴ * J).mulVecLin ∘ₗ W'.subtype
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy =>
    Subtype.ext (hnd y y.2 (hT ▸ (zero T y).2 hy))
  let f := LinearEquiv.ofInjectiveOfFinrankEq g hg (by simp [hW'])
  obtain ⟨T', hT'⟩ : ∃ T' : Matrix (Fin n) κ E, T'.mulVecLin = W'.subtype ∘ₗ f.symm.toLinearMap :=
    ⟨LinearMap.toMatrix' _, by rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']⟩
  have hr : LinearMap.range T'.mulVecLin = W' := by simp [hT', LinearMap.range_comp]
  have h3 : Tᴴ * J * T' = 1 := by
    refine Matrix.ext_of_mulVec_single fun s => ?_
    rw [← mulVec_mulVec, ← mulVecLin_apply T', hT', one_mulVec]
    exact f.apply_symm_apply _
  have h3' : T'ᴴ * J * T = 1 := by rw [gram_swap hJ, h3, conjTranspose_one]
  have h1 : Tᴴ * J * T = 0 := gram_eq_zero _ _ _ fun x y => iW _ (hT ▸ ⟨x, rfl⟩) _ (hT ▸ ⟨y, rfl⟩)
  have h2 : T'ᴴ * J * T' = 0 := gram_eq_zero _ _ _ fun x y => iW' _ (hr ▸ ⟨x, rfl⟩) _ (hr ▸ ⟨y, rfl⟩)
  let π : (Fin n → E) →ₗ[E] (κ → E) × (κ → E) := (Tᴴ * J).mulVecLin.prod (T'ᴴ * J).mulVecLin
  have hπ : ∀ a b, π (T' *ᵥ a + T *ᵥ b) = (a, b) := fun a b => by
    simp [π, mulVec_add, ← Matrix.mul_assoc, h1, h2, h3, h3']
  have hK : Module.finrank E (LinearMap.ker π) = Fintype.card (Fin m) := by
    have := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun x => ⟨_, hπ x.1 x.2⟩] at this
    simp at this ⊢
    omega
  obtain ⟨B, hB, hBr⟩ := exists_matrix_range _ hK
  have hmem : ∀ z, z ∈ LinearMap.ker π ↔ ∀ t ∈ W ⊔ W', star t ⬝ᵥ (J *ᵥ z) = 0 := fun z => by
    have : z ∈ LinearMap.ker π ↔ (Tᴴ * J) *ᵥ z = 0 ∧ (T'ᴴ * J) *ᵥ z = 0 := by simp [π]
    rw [this, ← zero, ← zero, hT, hr]
    refine ⟨fun h t ht => ?_, fun h => ⟨fun x hx => h x (Submodule.mem_sup_left hx),
      fun x hx => h x (Submodule.mem_sup_right hx)⟩⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ht
    rw [star_add, add_dotProduct, h.1 x hx, h.2 y hy, add_zero]
  refine ⟨T', B, hr, h3, fun h => ?_, fun z => hBr ▸ hmem z⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hall : ∀ x, star x ⬝ᵥ (J *ᵥ (B *ᵥ v)) = 0 := fun x => by
    obtain ⟨w, hw⟩ : x - (T' *ᵥ (π x).1 + T *ᵥ (π x).2) ∈ LinearMap.range B.mulVecLin := by
      rw [hBr, LinearMap.mem_ker, map_sub, hπ, sub_self]
    rw [eq_sub_iff_add_eq] at hw
    rw [← hw, star_add, add_dotProduct, mulVecLin_apply, form_mulVec, hv0, dotProduct_zero, zero_add]
    exact (hmem _).1 (hBr ▸ ⟨v, rfl⟩) _ (add_mem (Submodule.mem_sup_right (hr ▸ ⟨_, rfl⟩))
      (Submodule.mem_sup_left (hT ▸ ⟨_, rfl⟩)))
  have hz : J *ᵥ (B *ᵥ v) = 0 := funext fun s => by simpa [Pi.star_single] using hall (Pi.single s 1)
  exact hv (hB ((Matrix.eq_zero_of_mulVec_eq_zero hd hz).trans (map_zero B.mulVecLin).symm))
end GlobalTheory.AdaptedExists
