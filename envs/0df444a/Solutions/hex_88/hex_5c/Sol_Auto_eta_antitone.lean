-- Prove2me | solution 1 for Auto.eta_antitone
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:13:23.518128+00:00
-- url     : https://prove2.me/submissions/0c51c81b-8661-439d-b596-93c2c6333824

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

theorem solution {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : eta y ≤ eta x := by
  unfold eta
  exact Real.smoothTransition.monotone (by nlinarith)
