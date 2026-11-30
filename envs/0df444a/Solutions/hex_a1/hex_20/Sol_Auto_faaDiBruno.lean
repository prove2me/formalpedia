-- Prove2me | solution 1 for Auto.faaDiBruno
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:08:52.721029+00:00
-- url     : https://prove2.me/submissions/2c7901d5-de96-4748-a419-2fd1be8d773c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c5.hex_1b.Thm_Auto_aux_faaDiBruno_zero
public import Theorems.hex_0d.hex_e8.Thm_Auto_aux_faaDiBruno_positive

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) {nu t xi : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    |iteratedDeriv N (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu - 1) xi| ≤
      C_faaDiBruno N * |xi|⁻¹ ^ 2 := by
  by_cases hN : N = 0
  · subst N
    exact aux_faaDiBruno_zero hnu ht hxi
  · exact aux_faaDiBruno_positive N (Nat.pos_of_ne_zero hN) hnu ht hxi
end Auto
