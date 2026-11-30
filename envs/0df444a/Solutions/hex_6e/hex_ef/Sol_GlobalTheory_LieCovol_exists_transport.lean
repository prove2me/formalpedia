-- Prove2me | solution 1 for GlobalTheory.LieCovol.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:18:57.229667+00:00
-- url     : https://prove2.me/submissions/2cee3a2b-bc59-46d4-9582-33d03b9282ec

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
namespace GlobalTheory.LieCovol
theorem _root_.solution (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (τ : ι → (K →+* ℂ))
    (hτ : ∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (τ v) = w) (R : Type) [Fintype R] (j : ℕ) (r : R ≃ Fin j) :
    ∃ Ψ : (ι → R → ℂ) ≃L[ℝ] (InfinitePlace K → Fin j → ℂ), MeasurePreserving Ψ volume volume ∧
      ∀ x : R → K, Ψ (fun v q => τ v (x q)) = GlobalTheory.LatFacts.emb K j (fun a => x (r.symm a)) := by
  classical
  have hbij : Function.Bijective fun v => InfinitePlace.mk (τ v) := by
    refine ⟨fun v₁ v₂ h => ?_, fun w => (hτ w).exists⟩
    obtain ⟨v, -, hv⟩ := hτ (InfinitePlace.mk (τ v₂))
    exact (hv v₁ h).trans (hv v₂ rfl).symm
  let e : ι ≃ InfinitePlace K := Equiv.ofBijective _ hbij
  have he : ∀ w, InfinitePlace.mk (τ (e.symm w)) = w := fun w => e.apply_symm_apply w
  let g : InfinitePlace K → (ℂ ≃ₗᵢ[ℝ] ℂ) := fun w =>
    if w.embedding = τ (e.symm w) then LinearIsometryEquiv.refl ℝ ℂ else Complex.conjLIE
  let Ψl : (ι → R → ℂ) ≃ₗ[ℝ] (InfinitePlace K → Fin j → ℂ) :=
    ((LinearEquiv.funCongrLeft ℝ (R → ℂ) e.symm).trans
      (LinearEquiv.piCongrRight fun _ => LinearEquiv.funCongrLeft ℝ ℂ r.symm)).trans
      (LinearEquiv.piCongrRight fun w => LinearEquiv.piCongrRight fun _ => (g w).toLinearEquiv)
  have hΨ : ∀ c w a, Ψl c w a = g w (c (e.symm w) (r.symm a)) := fun c w a => rfl
  refine ⟨Ψl.toContinuousLinearEquiv, ?_, fun x => ?_⟩
  · have h12 : MeasurePreserving
        (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.arrowCongr' r (MeasurableEquiv.refl ℂ))) volume volume :=
      volume_preserving_arrowCongr' _ _ (volume_preserving_arrowCongr' _ _ (MeasurePreserving.id _))
    have h3 : MeasurePreserving (fun (y : InfinitePlace K → Fin j → ℂ) w a => g w (y w a)) volume volume :=
      measurePreserving_pi _ _ fun w => measurePreserving_pi _ _ fun _ => (g w).measurePreserving
    convert h3.comp h12 using 1
    funext c w a
    rfl
  · funext w a
    show Ψl _ w a = _
    rw [hΨ]
    simp only [GlobalTheory.LatFacts.emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hw : w.embedding = τ (e.symm w)
    · simp only [g, if_pos hw]
      rw [hw]
      rfl
    · simp only [g, if_neg hw, Complex.conjLIE_apply]
      have h2 := InfinitePlace.embedding_mk_eq (τ (e.symm w))
      rw [he w] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 hw
      · rw [h2, NumberField.ComplexEmbedding.conjugate_coe_eq]
end GlobalTheory.LieCovol
