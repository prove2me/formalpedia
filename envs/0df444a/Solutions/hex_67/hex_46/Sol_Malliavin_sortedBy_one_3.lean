-- Prove2me | solution 3 for Malliavin.sortedBy_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:53.274184+00:00
-- url     : https://prove2.me/submissions/f5a09720-4442-480f-b453-adeea0a78915

import Definitions.hex_91.hex_55.Def_Malliavin_Symmetrization
import Definitions.hex_03.hex_58.Def_Malliavin_Simplex
set_option autoImplicit false
open MeasureTheory Finset Set
open scoped ENNReal
noncomputable section
open Malliavin
variable {T : Type*} {E : Type*}
variable [LinearOrder T]
theorem solution (n : ℕ) : sortedBy T n 1 = simplex T n := by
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
  | (try unfold sortedBy; try unfold simplex; first | rfl | simp_all | ring | omega | grind | aesop)
