-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.arsinhSinIntegral_eq_parameterDouble
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:05:54.530403+00:00
-- url     : https://prove2.me/submissions/a5b70872-03ff-4c87-8f55-61cb06071a05

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_a4.hex_cb.Thm_SquareMaximality_Rectangle_Entropy_integral_parameterKernel_sin

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution :
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.arsinh (Real.sin θ)) =
      ∫ u in (0 : ℝ)..1,
        ∫ θ in (0 : ℝ)..Real.pi / 2, parameterKernel u θ := by
  let F : ℝ → ℝ → ℝ := fun θ u => parameterKernel u θ
  have hcont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ =>
      Real.sin p.1 / Real.sqrt (1 + (p.2 * Real.sin p.1) ^ 2))
    have hsin : Continuous (fun p : ℝ × ℝ => Real.sin p.1) :=
      Real.continuous_sin.comp continuous_fst
    have harg : Continuous (fun p : ℝ × ℝ =>
        1 + (p.2 * Real.sin p.1) ^ 2) := by fun_prop
    exact hsin.div (Real.continuous_sqrt.comp harg) fun p => by positivity
  have hint : IntegrableOn (Function.uncurry F)
      (uIoc (0 : ℝ) (Real.pi / 2) ×ˢ uIoc (0 : ℝ) 1) := by
    apply IntegrableOn.mono_set
      (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
    rintro ⟨θ, u⟩ ⟨hθ, hu⟩
    exact ⟨uIoc_subset_uIcc hθ, uIoc_subset_uIcc hu⟩
  calc
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.arsinh (Real.sin θ)) =
        ∫ θ in (0 : ℝ)..Real.pi / 2,
          ∫ u in (0 : ℝ)..1, F θ u := by
      apply intervalIntegral.integral_congr
      intro θ _hθ
      exact (integral_parameterKernel_sin θ).symm
    _ = ∫ u in (0 : ℝ)..1,
          ∫ θ in (0 : ℝ)..Real.pi / 2, F θ u :=
      intervalIntegral_intervalIntegral_swap hint
    _ = ∫ u in (0 : ℝ)..1,
          ∫ θ in (0 : ℝ)..Real.pi / 2, parameterKernel u θ := rfl
end SquareMaximality.Rectangle.Entropy
