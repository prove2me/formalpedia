-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.MeromorphicGerms.germOrder_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:10.802227+00:00
-- url     : https://prove2.me/submissions/ff282ce8-88f4-45d3-a72f-0917fc458ac3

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
  rfl
