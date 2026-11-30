-- Prove2me | solution 2 for Auto.eta_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:42:27.068134+00:00
-- url     : https://prove2.me/submissions/ec08f670-e8b1-43f7-a3f8-194a8e0bfc5f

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
theorem _root_.solution {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : eta y ≤ eta x :=
  Real.smoothTransition.monotone (by nlinarith)
end Auto
