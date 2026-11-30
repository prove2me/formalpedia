-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.ratio_le_contractionFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:59.313409+00:00
-- url     : https://prove2.me/submissions/30ad1d47-68cf-4312-b24a-70fe07bab37a

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution {l n : ℕ} (h : l ≤ n) :
    (l : ℝ) / (l + 1) ≤ contractionFactor n := by
  rw [ contractionFactor, div_le_div_iff₀ ] <;> norm_cast <;> nlinarith
end SphereOddDegree.BarycentricSubdivisionDiameter
