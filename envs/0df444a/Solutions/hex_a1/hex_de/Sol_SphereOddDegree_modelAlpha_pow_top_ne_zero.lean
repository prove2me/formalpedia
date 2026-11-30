-- Prove2me | solution 1 for SphereOddDegree.modelAlpha_pow_top_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:17.806727+00:00
-- url     : https://prove2.me/submissions/344d3376-a7e4-4b7e-bc51-3c1e5e398260

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Theorems.hex_4a.hex_8d.Thm_SphereOddDegree_modelAlpha_pow_ne_zero

set_option autoImplicit true
open Polynomial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    (modelAlpha n) ^ n ≠ 0 :=
  modelAlpha_pow_ne_zero n n le_rfl
end SphereOddDegree
