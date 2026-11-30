-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.tensor_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:21:21.19124+00:00
-- url     : https://prove2.me/submissions/39964729-c971-4e2d-8c77-a7bacdd71887

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar
import Theorems.hex_4a.hex_e0.Thm_GlobalTheory_HilbTensorRep_ext_op
import Theorems.hex_90.hex_c7.Thm_GlobalTheory_HilbTensorRep_continuous_tens
import Theorems.hex_43.hex_f8.Thm_GlobalTheory_HilbTensorRep_inner_inv
import Theorems.hex_5b.hex_05.Thm_GlobalTheory_HilbTensorRep_commutant_scalar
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
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep
variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {tens : (∀ i, H i) → Hs}
variable [DecidableEq ι]
variable {G : ι → Type} [∀ i, Group (G i)] {π : ∀ i, G i →* (H i →L[ℂ] H i)}
  {σs : (∀ i, G i) → (Hs →L[ℂ] Hs)}
omit [DecidableEq ι]
namespace GlobalTheory.HilbTensorRep
theorem _root_.solution [∀ i, CompleteSpace (H i)] [CompleteSpace Hs] [∀ i, TopologicalSpace (G i)]
    (hi : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range tens) : Set Hs))
    (hs : ∀ g x, σs g (tens x) = tens fun i => π i (g i) (x i))
    (hn : ∀ i g a, ‖π i g a‖ = ‖a‖) (hc : ∀ i a, Continuous fun g => π i g a)
    (hirr : ∀ i, ∀ S : Submodule ℂ (H i), IsClosed (S : Set (H i)) →
      (∀ g, ∀ v ∈ S, π i g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    σs 1 = 1 ∧ (∀ g h, σs (g * h) = σs g * σs h) ∧ (∀ g u, ‖σs g u‖ = ‖u‖) ∧
      (∀ u, Continuous fun g => σs g u) ∧ ∀ S : Submodule ℂ Hs, IsClosed (S : Set Hs) →
        (∀ g, ∀ u ∈ S, σs g u ∈ S) → S = ⊥ ∨ S = ⊤ := by
  classical
  have h1 : σs 1 = 1 := ext_op hd fun x => by
    rw [hs, one_apply_eq_self]
    congr 1
    funext i
    rw [Pi.one_apply, map_one, one_apply_eq_self]
  have hmul : ∀ g h, σs (g * h) = σs g * σs h := fun g h => ext_op hd fun x => by
    rw [mul_apply_eq_comp, hs h x, hs g, hs (g * h)]
    congr 1
    funext i
    rw [Pi.mul_apply, map_mul, mul_apply_eq_comp]
  have hnorm : ∀ g u, ‖σs g u‖ = ‖u‖ := by
    intro g u
    have hk : σs g⁻¹ (σs g u) = u := by
      rw [← mul_apply_eq_comp, ← hmul, inv_mul_cancel, h1,
        one_apply_eq_self]
    have h2 : ⟪σs g u, σs g u⟫_ℂ = ⟪u, u⟫_ℂ := by
      rw [← inner_inv hi hd hs hn g (σs g u) u, hk]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    have h3 : ‖σs g u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3
  have hcont_span : ∀ w ∈ Submodule.span ℂ (Set.range tens), Continuous fun g => σs g w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      have : (fun g => σs g (tens x)) = fun g => tens fun i => π i (g i) (x i) :=
        funext fun g => hs g x
      rw [this]
      exact (continuous_tens hi).comp
        (continuous_pi fun i => (hc i (x i)).comp (continuous_apply i))
    | zero => simpa only [map_zero] using continuous_const
    | add w w' _ _ hw hw' =>
      simp only [map_add]
      exact hw.add hw'
    | smul c w _ hw =>
      simp only [map_smul]
      exact hw.const_smul c
  refine ⟨h1, hmul, hnorm, fun u => ?_, fun S hS hSinv => ?_⟩
  · refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.mp (hd u) ε hε
    refine ⟨fun g => σs g w, hcont_span w hw, fun g => hεU ?_⟩
    rw [dist_eq_norm, ← map_sub, hnorm, ← dist_eq_norm]
    exact hdw
  · have : CompleteSpace S := hS.completeSpace_coe
    have horth : ∀ g, ∀ w ∈ Sᗮ, σs g w ∈ Sᗮ := by
      intro g w hw
      rw [Submodule.mem_orthogonal]
      intro s hs'
      have := inner_inv hi hd hs hn g⁻¹ w s
      rw [inv_inv] at this
      rw [this]
      exact Submodule.inner_right_of_mem_orthogonal (hSinv g⁻¹ s hs') hw
    have hP : ∀ g u, σs g (S.starProjection u) = S.starProjection (σs g u) := by
      intro g u
      symm
      refine Submodule.eq_starProjection_of_mem_orthogonal
        (hSinv g _ (S.starProjection_apply_mem u)) ?_
      rw [← map_sub]
      exact horth g _ (Submodule.sub_starProjection_mem_orthogonal u)
    obtain ⟨c, hc⟩ := commutant_scalar hi hd hs hn hirr (S.starProjection) hP
    by_cases hc0 : c = 0
    · left
      rw [Submodule.eq_bot_iff]
      intro s hs'
      rw [← Submodule.starProjection_eq_self_iff.mpr hs', hc, hc0, zero_smul,
        zero_apply]
    · right
      rw [Submodule.eq_top_iff']
      intro u
      have hu : u = c⁻¹ • S.starProjection u := by
        rw [hc, smul_apply, one_apply_eq_self, smul_smul,
          inv_mul_cancel₀ hc0, one_smul]
      rw [hu]
      exact S.smul_mem _ (S.starProjection_apply_mem u)
end GlobalTheory.HilbTensorRep
