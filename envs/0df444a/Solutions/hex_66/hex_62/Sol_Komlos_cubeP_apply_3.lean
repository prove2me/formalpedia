-- Prove2me | solution 3 for Komlos.cubeP_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:30:56.68576+00:00
-- url     : https://prove2.me/submissions/9440d270-f1f5-4332-b4fb-10817b4b17fb

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
theorem solution (d N : ℕ) (g : Fin d → ℤ) : cubeP d N g = cubeF d N g ^ 2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cubeP; try unfold cubeF; first | rfl | simp_all | ring | omega | grind | aesop)
