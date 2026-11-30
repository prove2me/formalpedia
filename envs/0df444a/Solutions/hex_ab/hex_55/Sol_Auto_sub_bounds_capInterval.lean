-- Prove2me | solution 1 for Auto.sub_bounds_capInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:22:40.618829+00:00
-- url     : https://prove2.me/submissions/44ed4415-6b57-452d-bada-16584fec9ddc

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {w t t' : ℝ} (_hw : 0 < w) :
    ∀ s ∈ capInterval w t, ∀ s' ∈ capInterval w t',
      |t - t'| - w ≤ |s - s'| ∧ |s - s'| ≤ |t - t'| + w := by
  rintro s ⟨hs1, hs2⟩ s' ⟨hs'1, hs'2⟩
  have h1 : |(s - s') - (t - t')| ≤ w := by
    rw [abs_le]
    constructor <;> linarith
  constructor
  · have := abs_sub_abs_le_abs_sub (t - t') (s - s')
    rw [show (t - t') - (s - s') = -((s - s') - (t - t')) by ring, abs_neg] at this
    linarith
  · have := abs_sub_abs_le_abs_sub (s - s') (t - t')
    linarith
end Auto
