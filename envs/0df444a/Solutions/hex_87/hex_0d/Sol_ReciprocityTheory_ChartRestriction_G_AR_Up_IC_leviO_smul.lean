-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IC.leviO_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:00:05.647071+00:00
-- url     : https://prove2.me/submissions/a2ed35aa-b6a6-4882-b4f8-8d7028419c63

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero


section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace IC
private lemma leviO_fderiv_lemma {m : ℕ} (c : ℝ) (f : V m → ℂ) (y : V m) :
    fderiv ℝ (fun w => (c : ℂ) * f w) y = (c : ℂ) • fderiv ℝ f y := by
  by_cases hf : DifferentiableAt ℝ f y
  · exact fderiv_const_mul hf _
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      have h2 : ¬ DifferentiableAt ℝ (fun w => (c : ℂ) * f w) y := by
        intro h
        apply hf
        refine (h.const_mul ((c : ℂ)⁻¹)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
        show f w = (c : ℂ)⁻¹ * ((c : ℂ) * f w)
        rw [← mul_assoc, inv_mul_cancel₀ hc', one_mul]
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt h2, smul_zero]
end IC
end
end ReciprocityTheory.ChartRestriction.G.AR.Up
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.AR.Up.IC
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IC
theorem _root_.solution {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r) (g : Frame X.Ψ r → ℝ) (t : ℝ)
    {z : V (nd X)} (hg : ContDiffAt ℝ 2 (fun w => g (cpt X x0 w)) z) (ξ : Fin (nd X) → ℂ) :
    leviO X x0 (fun x => t * g x) z ξ = t * leviO X x0 g z ξ := by
  show (leviV (nd X) (fun w => (((t * g (cpt X x0 w)) : ℝ) : ℂ)) z ξ).re =
    t * (leviV (nd X) (fun w => ((g (cpt X x0 w) : ℝ) : ℂ)) z ξ).re
  have hf : (fun w => (((t * g (cpt X x0 w)) : ℝ) : ℂ)) =
      fun w => (t : ℂ) * ((g (cpt X x0 w) : ℝ) : ℂ) := funext fun w => Complex.ofReal_mul _ _
  have hwdb : ∀ (k : Fin (nd X)) (f : V (nd X) → ℂ),
      wdb (nd X) k (fun w => (t : ℂ) * f w) = fun y => (t : ℂ) * wdb (nd X) k f y := by
    intro k f
    funext y
    simp only [wdb, leviO_fderiv_lemma, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hwd : ∀ (j : Fin (nd X)) (f : V (nd X) → ℂ) (y : V (nd X)),
      wd (nd X) j (fun w => (t : ℂ) * f w) y = (t : ℂ) * wd (nd X) j f y := by
    intro j f y
    simp only [wd, leviO_fderiv_lemma, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hf]
  simp only [leviV, hwdb, hwd, mul_assoc, ← Finset.mul_sum, Complex.re_ofReal_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.IC
