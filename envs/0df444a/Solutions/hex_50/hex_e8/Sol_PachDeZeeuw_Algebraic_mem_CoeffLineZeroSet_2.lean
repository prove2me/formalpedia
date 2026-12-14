-- Prove2me | solution 2 for PachDeZeeuw.Algebraic.mem_CoeffLineZeroSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:39.560552+00:00
-- url     : https://prove2.me/submissions/411cb397-65f5-41cb-a038-66d4f95d917a

import Mathlib
import Definitions.hex_4c.hex_c5.Def_PdzPrelim

open EuclideanGeometry
open scoped Topology
open PachDeZeeuw.Algebraic
open PachDeZeeuw.Algebraic.PlaneCurve
theorem solution {a : MvPolynomial (Fin 1) ℝ}
    {p : Point2} :
    p ∈ CoeffLineZeroSet a ↔ MvPolynomial.eval (fun _ : Fin 1 => p 1) a = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
