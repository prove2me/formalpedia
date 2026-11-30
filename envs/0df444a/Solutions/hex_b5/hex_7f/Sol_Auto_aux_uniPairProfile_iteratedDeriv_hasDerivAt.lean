-- Prove2me | solution 1 for Auto.aux_uniPairProfile_iteratedDeriv_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:41:08.211756+00:00
-- url     : https://prove2.me/submissions/eb2db378-c568-42bd-aa39-e7cd433e4f4d

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_9c.hex_e7.Thm_Auto_aux_uniPairProfile_smooth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n aux_uniPairProfile)
      (iteratedDeriv (n + 1) aux_uniPairProfile x) x := by
  have hdiff : Differentiable ℝ (iteratedDeriv n aux_uniPairProfile) := by
    apply ContDiff.differentiable_iteratedDeriv' n
    exact aux_uniPairProfile_smooth.of_le (by
      exact_mod_cast (show (n + 1 : ℕ∞) ≤ ⊤ by exact le_top))
  simpa only [iteratedDeriv_succ] using (hdiff x).hasDerivAt
end Auto
