-- Prove2me | solution 1 for Auto.aux_sum_Ico_int_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:16:02.203553+00:00
-- url     : https://prove2.me/submissions/d99c3fb7-7918-4e6b-b822-bed5f1c2e8d6

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {A : Type*} [AddCommGroup A] (f : ℤ → A)
    (a : ℤ) (N : ℕ) :
    (∑ r ∈ Finset.Ico a (a + (N : ℤ)), (f r - f (r + 1))) =
      f a - f (a + (N : ℤ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ha : a ≤ a + (N : ℤ) := by omega
    rw [show a + ((N + 1 : ℕ) : ℤ) = (a + (N : ℤ)) + 1 by omega]
    rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one ha]
    rw [ih]
    abel
end Auto
