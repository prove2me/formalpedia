-- Prove2me | solution 1 for Auto.eta_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:30:57.836128+00:00
-- url     : https://prove2.me/submissions/d43fd7d4-442e-487b-96f1-d4e15b2ca269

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
theorem _root_.solution (x : ℝ) : 0 ≤ eta x := Real.smoothTransition.nonneg _
end Auto
