-- Prove2me | solution 1 for Auto.aux_le_maxUpTo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:44:29.798083+00:00
-- url     : https://prove2.me/submissions/2860f4d4-6fea-4994-835d-e895cdfd450b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (f : ℕ → ℝ) {nu N : ℕ} (hnu : nu ≤ N) :
    f nu ≤ aux_maxUpTo f N := by
  unfold aux_maxUpTo
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨nu, Finset.mem_range.mpr (Nat.lt_succ_of_le hnu), rfl⟩
end Auto
