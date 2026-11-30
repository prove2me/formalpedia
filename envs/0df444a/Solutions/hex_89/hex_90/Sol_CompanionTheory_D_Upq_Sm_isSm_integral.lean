-- Prove2me | solution 1 for CompanionTheory.D.Upq.Sm.isSm_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:23:20.482389+00:00
-- url     : https://prove2.me/submissions/5d36c512-38f6-4253-aa7e-7903af09b0bc

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_54.hex_a4.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SigmaFiniteQuotients_Exists
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_67.hex_a1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_ParametricIntegralSmoothness_IntCommute
import Theorems.hex_af.hex_18.Thm_CompanionTheory_D_Upq_Sm_SmOn_exists_contDiff
import Theorems.hex_68.hex_ee.Thm_CompanionTheory_D_Upq_Sm_contDiff_integral_param
import Theorems.hex_9b.hex_cf.Thm_CompanionTheory_D_Upq_Quot_IsHaarOnM_lt_top_of_isCompact
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_a9.hex_94.Thm_CompanionTheory_D_Upq_Sm_SmOn_of_contDiff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold Convolution
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
open PI CompanionTheory.D.Upq.ModEx
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {G : Set (Mat n)} {σ : Mat n → (H →L[ℂ] H)} {hG : IsMatGroup G}
namespace CompanionTheory.D.Upq.Sm
theorem _root_.solution (hG : IsMatGroup G) (h : RepOn G σ) {v : H} (hv : IsSm G σ v)
    {μ : Measure (MtM n)} (hμ : IsHaarOnM G μ) {f : MtM n → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) : IsSm G σ (∫ g, f g • σ (Matrix.of g) v ∂μ) := by
  haveI : IsFiniteMeasureOnCompacts μ := ⟨fun _ hK => Quot.IsHaarOnM.lt_top_of_isCompact hG hμ hK⟩
  obtain ⟨F, hF, hFv⟩ := SmOn.exists_contDiff hv hG.1
  have hae : ∀ᵐ g ∂μ, Matrix.of g ∈ G := hμ.2.2.1
  have h1 := contDiff_integral_param (P := Mat n) (E := MtM n) (μ := μ) hf hc
    (F := fun q => F (q.1 * Matrix.of q.2)) (hF.comp contDiff_mul)
  refine (SmOn.of_contDiff h1).congr fun a ha => ?_
  have hi : Integrable (fun g : MtM n => f g • σ (Matrix.of g) v) μ := by
    have hFc : Continuous fun g : MtM n => F (Matrix.of g) := hF.continuous
    refine ((hf.smul hFc).integrable_of_hasCompactSupport hc.smul_right).congr ?_
    filter_upwards [hae] with g hg
    rw [← hFv _ hg]; rfl
  rw [← (σ a).integral_comp_comm hi]
  refine integral_congr_ae ?_
  filter_upwards [hae] with g hg
  rw [map_smul, hFv _ (h.mul_mem _ ha _ hg), h.apply_mul ha hg]
end CompanionTheory.D.Upq.Sm
