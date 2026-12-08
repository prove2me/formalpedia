-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.MeromorphicGerms.germOrder_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:15.942725+00:00
-- url     : https://prove2.me/submissions/466b5565-d8e8-497b-a0a8-b4f112d8e796

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.Polynomial.AlgebraMap
import Definitions.hex_66.hex_69.Def_QEC_Coding_AlgebraicGeometry_Places_MeromorphicGerms
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.MeromorphicGerms
open Filter Topology
noncomputable section
theorem solution (x : ℂ) (f : ℂ → ℂ) :
    germOrder x (f : Germ (𝓝[≠] x) ℂ) = meromorphicOrderAt f x := by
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
  | (try unfold Germ; try unfold meromorphicOrderAt; first | rfl | simp_all | ring | omega | grind | aesop)
