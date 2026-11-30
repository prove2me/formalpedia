-- Prove2me | solution 1 for Auto.aux_secondGaussianS_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:31:34.106363+00:00
-- url     : https://prove2.me/submissions/7dd93722-64ed-4af1-b60a-57262f434ca0

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_29.hex_5e.Thm_Auto_aux_secondGaussianS_real_contDiffAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (t nu x : ℝ)
    (ht : Real.sqrt 3 / 2 ≤ t) (hx : x ≠ 0) :
    ContDiffAt ℝ N (aux_secondGaussianS t nu) x := by
  have hreal := aux_secondGaussianS_real_contDiffAt N t nu x ht hx
  change ContDiffAt ℝ N
    (fun y : ℝ => (((1 - Auto.gaussian (t * y)) ^ nu - 1 : ℝ) : ℂ)) x
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    (Complex.ofRealCLM.contDiff).contDiffAt.comp x hreal
end Auto
