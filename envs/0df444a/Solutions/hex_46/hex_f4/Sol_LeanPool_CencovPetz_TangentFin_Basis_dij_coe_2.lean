-- Prove2me | solution 2 for LeanPool.CencovPetz.TangentFin.Basis.dij_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:45.430549+00:00
-- url     : https://prove2.me/submissions/90b94bfe-fb4a-4e4c-9943-c2775b9b745c

module
public import Definitions.hex_50.hex_b7.Def_LeanPool_CencovPetz_UniformSimplex
public import Definitions.hex_fe.hex_86.Def_LeanPool_CencovPetz_MonotoneMetric
public import Definitions.hex_7a.hex_bd.Def_LeanPool_CencovPetz_PermutationInvariance
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Definitions.hex_83.hex_ab.Def_LeanPool_CencovPetz_PermutationInvariantBilinForm
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
universe u
variable {n : ℕ}
open LeanPool.CencovPetz.TangentFin
open LeanPool.CencovPetz.TangentFin.Basis
theorem solution (i j : Fin n) (k : Fin n) :
    (dij (n := n) i j : Fin n → ℝ) k = e (n := n) i k - e (n := n) j k := by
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
