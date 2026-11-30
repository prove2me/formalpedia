-- Prove2me | solution 1 for GlobalTheory.fderiv_fderiv_comp_affine_of_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:12:21.270526+00:00
-- url     : https://prove2.me/submissions/e9489921-d0ee-4f12-84f9-cf475bd3962b

import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDiscStatement
import Definitions.hex_01.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogGrowthExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (a : E) (L : ℂ →L[ℝ] E) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (ζ : ℂ) (hζ : a + L ζ ∈ U) (u v : ℂ) :
    fderiv ℝ (fderiv ℝ (fun y => f (a + L y))) ζ u v =
      fderiv ℝ (fderiv ℝ f) (a + L ζ) (L u) (L v) := by
  have hA : ∀ y, HasFDerivAt (fun y : ℂ => a + L y) L y := fun y => by
    simpa using (L.hasFDerivAt (x := y)).const_add a
  have hV : IsOpen {y : ℂ | a + L y ∈ U} := hU.preimage (by fun_prop)
  have hev : fderiv ℝ (fun y => f (a + L y)) =ᶠ[𝓝 ζ] fun y => (fderiv ℝ f (a + L y)).comp L := by
    filter_upwards [hV.mem_nhds hζ] with y hy
    have hfd : DifferentiableAt ℝ f (a + L y) :=
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    exact (hfd.hasFDerivAt.comp y (hA y)).fderiv
  rw [hev.fderiv_eq]
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (a + L ζ) := by
    have := (hf.contDiffAt (hU.mem_nhds hζ)).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
    exact this.differentiableAt one_ne_zero
  have hT : HasFDerivAt (fun y => (fderiv ℝ f (a + L y)).comp L)
      (((ContinuousLinearMap.compL ℝ ℂ E ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ f) (a + L ζ)).comp L)) ζ := by
    have h1 := hf2.hasFDerivAt.comp ζ (hA ζ)
    exact ((ContinuousLinearMap.compL ℝ ℂ E ℝ).flip L).hasFDerivAt.comp ζ h1
  rw [hT.fderiv]
  simp
end GlobalTheory
