-- Prove2me | solution 1 for chaining_approximation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:32.437437+00:00
-- url     : https://prove2.me/submissions/d3204d9d-de4f-4036-b560-2c8940f05c40

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_a1.hex_fc.Thm_exists_near_in_net

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {D : ℝ} (dn : DyadicNets s D) {x : A} (hx : x ∈ s) (K : ℕ) :
    ∃ y ∈ dn.nets K, dist x y ≤ dyadicScale D K :=
  exists_near_in_net (dn.isNet K) hx
