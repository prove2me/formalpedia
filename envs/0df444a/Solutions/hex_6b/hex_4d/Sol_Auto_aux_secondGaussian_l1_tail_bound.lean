-- Prove2me | solution 1 for Auto.aux_secondGaussian_l1_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:28:19.456349+00:00
-- url     : https://prove2.me/submissions/2867a5ba-0c10-4a33-ae1a-f8db2ebeb319

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_66.hex_ec.Thm_Auto_aux_secondGaussian_tail_closed_integrable
public import Theorems.hex_06.hex_25.Thm_Auto_aux_secondGaussian_tail_closed_integral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {g : ℝ → ℂ} (A : ℝ) (hg : Integrable g)
    (hpoint : ∀ x : ℝ,
      ‖g x‖ ≤ A * (if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0)) :
    (∫ x : ℝ, ‖g x‖) ≤ 4 * A := by
  let tail : ℝ → ℝ := fun x =>
    if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0
  have htail : Integrable tail := by
    simpa only [tail] using aux_secondGaussian_tail_closed_integrable
  calc
    (∫ x : ℝ, ‖g x‖) ≤ ∫ x : ℝ, A * tail x :=
      MeasureTheory.integral_mono hg.norm (htail.const_mul A) (fun x => by
        simpa only [tail] using hpoint x)
    _ = A * ∫ x : ℝ, tail x := MeasureTheory.integral_const_mul A tail
    _ = 4 * A := by
      rw [show (∫ x : ℝ, tail x) = 4 by
        calc
          (∫ x : ℝ, tail x) = ∫ x : ℝ,
              if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0 := by rfl
          _ = 4 := aux_secondGaussian_tail_closed_integral]
      ring
end Auto
