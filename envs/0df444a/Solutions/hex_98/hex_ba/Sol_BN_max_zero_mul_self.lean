-- Prove2me | solution 1 for BN.max_zero_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:44:48.21274+00:00
-- url     : https://prove2.me/submissions/8f03b725-1ac8-4337-a146-dd4fdc437c94

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution (x : ℝ) : max x 0 * x = (max x 0) ^ 2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, zero_mul, zero_pow (by decide)]
  · rw [max_eq_left hx, pow_two]
end BN
