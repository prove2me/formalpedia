-- Prove2me | solution 1 for Auto.aux_secondGaussian_tail_closed_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:22:30.51335+00:00
-- url     : https://prove2.me/submissions/ba71617e-892a-4bf3-9f4a-8fa67361018d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_56.hex_2f.Thm_Auto_aux_secondGaussian_tail_closed_ae_eq
public import Theorems.hex_e7.hex_64.Thm_Auto_aux_secondGaussian_openTail_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Integrable (fun x : ℝ => if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) := by
  exact aux_secondGaussian_openTail_integrable.congr aux_secondGaussian_tail_closed_ae_eq.symm
end Auto
