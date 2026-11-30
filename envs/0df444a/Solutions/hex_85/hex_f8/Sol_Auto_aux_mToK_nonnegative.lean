-- Prove2me | solution 1 for Auto.aux_mToK_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:41:13.347359+00:00
-- url     : https://prove2.me/submissions/2cc4970e-3f0e-42bb-843e-4da4184801bd

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (M : MKernel k)
    (hM_nonneg : ∀ y, 0 ≤ M y) (z : RealVector k × ℝ) :
    0 ≤ mToK k hk M z := by
  unfold mToK
  apply integral_nonneg
  intro p
  exact hM_nonneg _
end Auto
