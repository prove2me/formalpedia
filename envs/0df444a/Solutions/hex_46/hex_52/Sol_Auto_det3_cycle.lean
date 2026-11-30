-- Prove2me | solution 1 for Auto.det3_cycle
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T12:13:25.083326+00:00
-- url     : https://prove2.me/submissions/3c6ef8a0-4c9e-49a1-90cc-f807980ff0e8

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

theorem solution (u v w : EuclideanSpace ℝ (Fin 3)) : det3 w u v = det3 u v w := by
  unfold det3
  ring
