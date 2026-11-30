-- Prove2me | solution 1 for GlobalTheory.HomCovolume.exists_idealLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:32:02.114531+00:00
-- url     : https://prove2.me/submissions/c880d8b1-74d8-4493-99f7-3caef9a78020

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Theorems.hex_93.hex_77.Thm_GlobalTheory_HomCovolume_HasCov_of_measurePreserving
import Theorems.hex_e0.hex_ae.Thm_GlobalTheory_HomCovolume_vInv_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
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
attribute [local simp] GlobalTheory.mem_prodLpLattice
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HomCovolume
theorem _root_.solution (hE : IsTotallyComplex E) (a : FractionalIdeal (𝓞 E)⁰ E) (ha : a ≠ 0) :
    ∃ L : Submodule ℤ (InfinitePlace E → ℂ), (∀ z, z ∈ L ↔ ∃ y ∈ a, ∀ w, z w = w.embedding y) ∧
      HasCov volume L ((FractionalIdeal.absNorm a : ℝ) * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E) := by
  classical
  have hc : ∀ w : InfinitePlace E, w.IsComplex := fun w => hE.isComplex w
  have : IsEmpty {w : InfinitePlace E // w.IsReal} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.mpr (hc w.1) w.2⟩

  let σ : InfinitePlace E ≃ {w : InfinitePlace E // w.IsComplex} := (Equiv.subtypeUnivEquiv hc).symm
  let e₁ : (InfinitePlace E → ℂ) ≃ₗ[ℝ] ({w : InfinitePlace E // w.IsComplex} → ℂ) :=
    LinearEquiv.piCongrLeft ℝ (fun _ => ℂ) σ
  let e₂ : ({w : InfinitePlace E // w.IsComplex} → ℂ) ≃ₗ[ℝ] mixedEmbedding.mixedSpace E :=
    (LinearEquiv.uniqueProd).symm
  let e : (InfinitePlace E → ℂ) ≃L[ℝ] mixedEmbedding.mixedSpace E :=
    (e₁.trans e₂).toContinuousLinearEquiv
  have he_apply : ∀ z, e z = ((0 : {w : InfinitePlace E // w.IsReal} → ℝ), fun w => z w.1) := by
    intro z
    ext w
    · exact (IsEmpty.false w).elim
    · simp [e, e₁, e₂, σ, LinearEquiv.piCongrLeft]
  have hrel : ∀ z : InfinitePlace E → ℂ,
      MeasurableEquiv.piCongrLeft (fun _ => ℂ) σ z = fun w => z w.1 := by
    intro z
    ext ⟨w, hw⟩
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℂ) σ z w
  have hprod : MeasurePreserving (fun x : {w : InfinitePlace E // w.IsComplex} → ℂ =>
      ((0 : {w : InfinitePlace E // w.IsReal} → ℝ), x)) volume
      (volume : Measure (mixedEmbedding.mixedSpace E)) := by
    refine ⟨measurable_prodMk_left, ?_⟩
    rw [Measure.volume_eq_prod, volume_pi (α := fun _ : {w : InfinitePlace E // w.IsReal} => ℝ),
      Measure.pi_of_empty _ 0, Measure.dirac_prod]
  have he : MeasurePreserving e volume volume := by
    have h := hprod.comp (volume_measurePreserving_piCongrLeft (fun _ => ℂ) σ)
    have hfun : (⇑e : (InfinitePlace E → ℂ) → mixedEmbedding.mixedSpace E) =
        (fun x : {w : InfinitePlace E // w.IsComplex} → ℂ =>
          ((0 : {w : InfinitePlace E // w.IsReal} → ℝ), x)) ∘ MeasurableEquiv.piCongrLeft (fun _ => ℂ) σ := by
      funext z
      rw [he_apply, Function.comp_apply, hrel]
    rw [hfun]
    exact h

  let I : (FractionalIdeal (𝓞 E)⁰ E)ˣ := Units.mk0 a ha
  refine ⟨(mixedEmbedding.idealLattice E I).comap ((e : (InfinitePlace E → ℂ) →ₗ[ℝ] _).restrictScalars ℤ),
    fun z => ?_, ?_⟩
  · change e z ∈ mixedEmbedding.idealLattice E I ↔ _
    rw [mixedEmbedding.mem_idealLattice]
    constructor
    · rintro ⟨y, hy, hyz⟩
      refine ⟨y, hy, fun w => ?_⟩
      have h2 := congrArg (fun p => p.2 (σ w)) hyz
      simp only [he_apply] at h2
      rw [mixedEmbedding.mixedEmbedding_apply_isComplex] at h2
      exact h2.symm
    · rintro ⟨y, hy, hyz⟩
      refine ⟨y, hy, ?_⟩
      rw [he_apply]
      ext w
      · exact (IsEmpty.false w).elim
      · rw [mixedEmbedding.mixedEmbedding_apply_isComplex]
        exact (hyz w.1).symm
  · refine HasCov.of_measurePreserving e he (L' := mixedEmbedding.idealLattice E I) (fun _ => Iff.rfl)
      ⟨inferInstance, inferInstance, ?_⟩
    rw [mixedEmbedding.covolume_idealLattice, vInv_pow E hE, Units.val_mk0, mul_assoc]
end GlobalTheory.HomCovolume
