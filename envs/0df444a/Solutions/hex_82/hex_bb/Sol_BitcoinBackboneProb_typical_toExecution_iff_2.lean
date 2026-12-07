-- Prove2me | solution 2 for BitcoinBackboneProb.typical_toExecution_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:03.539491+00:00
-- url     : https://prove2.me/submissions/51f81635-c541-44bb-8b1c-b61038a68e16

import Definitions.hex_03.hex_5b.Def_BitcoinBackboneProb
import Definitions.hex_2a.hex_2c.Def_BitcoinBackbone
open BitcoinBackboneProb BitcoinBackbone
open MeasureTheory ProbabilityTheory
theorem solution {n t : ℕ} (ω : Trace n t) (lam L : ℕ)
    (base advParent : ℕ → ℕ → BitcoinBackbone.Chain) :
    (toExecution ω L base advParent).Typical lam ↔ TypicalTrunc ω lam L := by 
  first | exact Iff.rfl | rfl | simp
