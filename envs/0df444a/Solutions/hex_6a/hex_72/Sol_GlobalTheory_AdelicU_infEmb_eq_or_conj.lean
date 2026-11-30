-- Prove2me | solution 1 for GlobalTheory.AdelicU.infEmb_eq_or_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:54:54.964047+00:00
-- url     : https://prove2.me/submissions/40c0f289-6b22-4e8f-a238-bd9d40ec0930

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (w : InfinitePlace F)
variable {F w}
variable (F w)
variable {F w}
namespace GlobalTheory.AdelicU
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (τ τ' : EmbOver E w) :
    infEmb τ' = infEmb τ ∨ infEmb τ' = (starRingEnd ℂ).comp (infEmb τ) := by
  obtain ⟨hF, hE, h2, hc⟩ := h
  have hw : w.IsReal := hF.isReal w
  have hext : ∀ a : w.Completion, starRingEnd ℂ (InfinitePlace.Completion.extensionEmbedding w a) =
      InfinitePlace.Completion.extensionEmbedding w a := fun a => by
    rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw]
    exact Complex.conj_ofReal _
  have hwe : (starRingEnd ℂ).comp w.embedding = w.embedding :=
    (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw))
  let : Algebra F ℂ := w.embedding.toAlgebra
  let toA : EmbOver E w → (E →ₐ[F] ℂ) := fun t => { t.1 with commutes' := fun a => RingHom.congr_fun t.2 a }
  have toA_inj : ∀ s t : EmbOver E w, toA s = toA t → s = t := fun s t e =>
    Subtype.ext (RingHom.ext fun x => by simpa [toA] using DFunLike.congr_fun e x)
  let ρ : EmbOver E w := ⟨(starRingEnd ℂ).comp τ.1, by rw [RingHom.comp_assoc, τ.2, hwe]⟩
  have hρ : ρ ≠ τ := by
    intro e
    have hr : ComplexEmbedding.IsReal τ.1 := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by
      have := RingHom.congr_fun (congrArg Subtype.val e) x
      simpa [ComplexEmbedding.conjugate_coe_eq, ρ] using this)
    exact (InfinitePlace.isComplex_mk_iff.1 (hE.isComplex (InfinitePlace.mk τ.1))) hr
  have key : τ' = τ ∨ τ' = ρ := by
    by_contra hne
    push Not at hne
    have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
    have hcard : Nat.card (E →ₐ[F] ℂ) ≤ 2 := by
      rw [← Field.finSepDegree_eq_of_isAlgClosed F E ℂ, ← h2]
      exact Field.finSepDegree_le_finrank F E
    have hne0 : Nat.card (E →ₐ[F] ℂ) ≠ 0 := by
      rw [← Field.finSepDegree_eq_of_isAlgClosed F E ℂ]
      exact NeZero.ne _
    have : Finite (E →ₐ[F] ℂ) := Nat.finite_of_card_ne_zero hne0
    let := Fintype.ofFinite (E →ₐ[F] ℂ)
    classical
    have h3 : ({toA τ', toA τ, toA ρ} : Finset (E →ₐ[F] ℂ)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, fun e => hne.1 (toA_inj _ _ e), fun e => hne.2 (toA_inj _ _ e),
        fun e => hρ (toA_inj _ _ e).symm, rfl⟩
    have := Finset.card_le_univ ({toA τ', toA τ, toA ρ} : Finset (E →ₐ[F] ℂ))
    rw [h3, ← Nat.card_eq_fintype_card] at this
    omega
  rcases key with e | e
  · left
    rw [e]
  · right
    apply RingHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      rw [e, infEmb_tmul]
      simp only [RingHom.comp_apply]
      rw [infEmb_tmul, map_mul, hext]
      try rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
end GlobalTheory.AdelicU
