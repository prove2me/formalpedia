-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:28:18.738001+00:00
-- url     : https://prove2.me/submissions/f9213c13-bca7-4bac-9d76-4ad55408d0db

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4f.hex_4b.Thm_Auto_aux_C_faaDiBruno_zero_le
public import Theorems.hex_1c.hex_d0.Thm_Auto_aux_C_faaDiBruno_nonzero_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_faaDiBruno N ≤ (2 : ℝ) ^ (10 * (N + 1) ^ 3) := by
  by_cases hN : N = 0
  · subst N
    calc
      C_faaDiBruno 0 ≤ 72 := aux_C_faaDiBruno_zero_le
      _ ≤ (2 : ℝ) ^ (10 * (0 + 1) ^ 3) := by norm_num
  · exact aux_C_faaDiBruno_nonzero_bound N hN
end Auto
