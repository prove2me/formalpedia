-- Prove2me | solution 2 for Auto.diam_capInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:29:47.964816+00:00
-- url     : https://prove2.me/submissions/7938f639-130b-4337-b0cb-b6c5b71bfacb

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
theorem _root_.solution {w t : ℝ} (_hw : 0 < w) :
    ∀ s ∈ capInterval w t, ∀ s' ∈ capInterval w t, |s - s'| ≤ w := by
  rintro s ⟨hs1, hs2⟩ s' ⟨hs'1, hs'2⟩
  rw [abs_le]
  constructor <;> linarith
end Auto
