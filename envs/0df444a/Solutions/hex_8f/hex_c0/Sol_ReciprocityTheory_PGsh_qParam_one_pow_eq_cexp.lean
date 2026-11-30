-- Prove2me | solution 1 for ReciprocityTheory.PGsh.qParam_one_pow_eq_cexp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:30.539314+00:00
-- url     : https://prove2.me/submissions/e665be7d-a563-4b98-8719-b9d9cb488c86

import Mathlib
import Definitions.hex_ed.hex_34.Def_ReciprocityTheory_DualLattices_HasSumNormalizedDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Function
open scoped Real Manifold Topology
open ReciprocityTheory ReciprocityTheory.PGsh
local notation "𝕢" => Periodic.qParam
namespace ReciprocityTheory.PGsh
theorem _root_.solution (z : ℂ) (m : ℕ) :
    𝕢 1 z ^ m = cexp (2 * π * I * m * z) := by
  rw [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
end ReciprocityTheory.PGsh
