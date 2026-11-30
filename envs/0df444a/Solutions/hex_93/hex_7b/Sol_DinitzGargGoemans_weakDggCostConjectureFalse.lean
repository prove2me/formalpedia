-- Prove2me | solution 1 for DinitzGargGoemans.weakDggCostConjectureFalse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T09:06:22.432987+00:00
-- url     : https://prove2.me/submissions/03073de3-461d-4a72-9efa-0f4d4a8fdcdc

import Definitions.hex_92.hex_32.Def_DinitzGargGoemans_Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_a5.hex_79.Def_DinitzGargGoemans_Proof
import Theorems.hex_bf.hex_c2.Thm_DinitzGargGoemans_counterexampleWellFormed
import Theorems.hex_36.hex_cd.Thm_DinitzGargGoemans_splitFlowFeasible
import Theorems.hex_55.hex_cd.Thm_DinitzGargGoemans_noWeakDggRounding

set_option autoImplicit true
open scoped BigOperators
open DinitzGargGoemans
namespace DinitzGargGoemans
theorem _root_.solution :
    ¬ (∀ (I : PathFlowInstance Commodity RouteChoice Arc)
        (f : Commodity → RouteChoice → ℚ),
        wellFormedInstance I ∧ fractionalFeasible I f →
          weakDggProperty I f) := by
  intro h
  exact noWeakDggRounding
    (h counterexampleInstance splitFlow
      ⟨counterexampleWellFormed, splitFlowFeasible⟩)
end DinitzGargGoemans
