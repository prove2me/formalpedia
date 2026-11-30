-- Prove2me | solution 1 for HansonWright.exp_le_chord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:44.630512+00:00
-- url     : https://prove2.me/submissions/251039b2-80cd-4f8e-8d85-84902c3bf5e6

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {R t x : ℝ} (hR : 0 < R) (hx : x ∈ Set.Icc (-R) R) :
    exp (t * x) ≤ ((R - x) / (2 * R)) * exp (t * (-R)) +
      ((x + R) / (2 * R)) * exp (t * R) := by
  let w : Fin 2 → ℝ :=
    fun i => if i = 0 then (R - x) / (2 * R) else (x + R) / (2 * R)
  let p : Fin 2 → ℝ := fun i => if i = 0 then t * (-R) else t * R
  have hden : 0 < 2 * R := by positivity
  have hw0 : 0 ≤ (R - x) / (2 * R) :=
    div_nonneg (sub_nonneg.mpr hx.2) hden.le
  have hw1 : 0 ≤ (x + R) / (2 * R) := by
    refine div_nonneg ?_ hden.le
    linarith [hx.1]
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · simpa [w] using hw0
    · simpa [w] using hw1
  have hw_sum : ∑ i : Fin 2, w i = 1 := by
    simp [w]
    field_simp [hR.ne']
    ring
  have hp_mem : ∀ i ∈ (Finset.univ : Finset (Fin 2)), p i ∈ (Set.univ : Set ℝ) := by
    simp
  have hconv := convexOn_exp.map_sum_le (s := Set.univ) (t := Finset.univ)
    (w := w) (p := p) hw_nonneg hw_sum hp_mem
  have harg : (∑ i : Fin 2, w i • p i) = t * x := by
    simp [w, p]
    field_simp [hR.ne']
    ring
  have hrhs : (∑ i : Fin 2, w i • exp (p i)) =
      ((R - x) / (2 * R)) * exp (t * (-R)) +
        ((x + R) / (2 * R)) * exp (t * R) := by
    simp [w, p]
  rw [harg, hrhs] at hconv
  simpa [smul_eq_mul] using hconv
end HansonWright
