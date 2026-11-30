-- Prove2me | solution 1 for SphereOddDegree.modelAlpha_pow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:14.976797+00:00
-- url     : https://prove2.me/submissions/eecc7b4d-287f-40ce-bed6-7ecdf6cc2072

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Theorems.hex_ca.hex_c1.Thm_SphereOddDegree_modelAlpha_pow_eq_zero_iff

set_option autoImplicit true
open Polynomial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n k : ℕ) (hk : k ≤ n) :
    (modelAlpha n) ^ k ≠ 0 := by
  rw [Ne, modelAlpha_pow_eq_zero_iff]
  omega
end SphereOddDegree
