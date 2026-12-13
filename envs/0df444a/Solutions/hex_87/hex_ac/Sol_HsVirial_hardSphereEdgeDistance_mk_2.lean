-- Prove2me | solution 2 for HsVirial.hardSphereEdgeDistance_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:55.684562+00:00
-- url     : https://prove2.me/submissions/9ac85684-0391-42ab-9e0a-98193ae12478

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
theorem solution {V : Type*} {d : Nat}
    (position : V → HSPosition d) (i j : V) :
    hardSphereEdgeDistance position s(i, j) = ‖position i - position j‖ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold position; first | rfl | ring | abel | norm_num | simp_all | grind)
