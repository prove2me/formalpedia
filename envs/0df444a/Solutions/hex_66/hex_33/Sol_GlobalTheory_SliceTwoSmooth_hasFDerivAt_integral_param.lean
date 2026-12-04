-- Prove2me | solution 1 for GlobalTheory.SliceTwoSmooth.hasFDerivAt_integral_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:37:03.752154+00:00
-- url     : https://prove2.me/submissions/4dc2a9b8-1430-4065-9d43-52390fce9bf8

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceCuspForm
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwoSmooth
open Topology Filter
open scoped ContDiff
variable {X P : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
namespace GlobalTheory.SliceTwoSmooth
theorem _root_.solution (ν : Measure X) [IsFiniteMeasure ν] {U : Set P} (hU : IsOpen U) {S : Set X}
    (hS : IsCompact S) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (H : X → P → F)
    (hrep : ∀ u, ∃ v ∈ S, H u = H v) (hd : ∀ u, DifferentiableOn ℝ (H u) U)
    (h0 : ContinuousOn (fun p : X × P => H p.1 p.2) (Set.univ ×ˢ U))
    (h1 : ContinuousOn (fun p : X × P => fderiv ℝ (H p.1) p.2) (Set.univ ×ˢ U)) {x₀ : P} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ u, H u x ∂ν) (∫ u, fderiv ℝ (H u) x₀ ∂ν) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hcb : Metric.closedBall x₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact (S ×ˢ Metric.closedBall x₀ (ε / 2)) := hS.prod (isCompact_closedBall _ _)
  have hsub : S ×ˢ Metric.closedBall x₀ (ε / 2) ⊆ Set.univ ×ˢ U := Set.prod_mono (Set.subset_univ _) hcb
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h1.mono hsub)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (h0.mono hsub)
  have bd : ∀ u, ∀ x ∈ Metric.closedBall x₀ (ε / 2), ‖fderiv ℝ (H u) x‖ ≤ C := fun u x hx => by
    obtain ⟨v, hv, e⟩ := hrep u
    rw [e]; exact hC (v, x) ⟨hv, hx⟩
  have bd0 : ∀ u, ‖H u x₀‖ ≤ C0 := fun u => by
    obtain ⟨v, hv, e⟩ := hrep u
    rw [e]; exact hC0 (v, x₀) ⟨hv, Metric.mem_closedBall_self (by linarith)⟩
  have hcx : ∀ x ∈ U, Continuous fun u => H u x := fun x hx =>
    h0.comp_continuous (continuous_id.prodMk continuous_const) fun u => ⟨trivial, hx⟩
  have hcx' : Continuous fun u => fderiv ℝ (H u) x₀ :=
    h1.comp_continuous (continuous_id.prodMk continuous_const) fun u => ⟨trivial, hx₀⟩
  have hball2 : Metric.ball x₀ (ε / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (by linarith)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C) hball2
    (Filter.eventually_of_mem (hU.mem_nhds hx₀) fun x hx => (hcx x hx).aestronglyMeasurable)
    (Integrable.of_bound (hcx x₀ hx₀).aestronglyMeasurable C0 (.of_forall bd0)) hcx'.aestronglyMeasurable
    (.of_forall fun u x hx => bd u x (Metric.ball_subset_closedBall hx)) (integrable_const C)
    (.of_forall fun u x hx =>
      ((hd u).differentiableAt (hU.mem_nhds (hcb (Metric.ball_subset_closedBall hx)))).hasFDerivAt)
end GlobalTheory.SliceTwoSmooth
