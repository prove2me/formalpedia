-- Prove2me | solution 3 for BitcoinBackboneProb.typical_toExecution_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:05:15.035707+00:00
-- url     : https://prove2.me/submissions/1592e3e9-a97e-40a5-b346-f1a547c484a8

import Definitions.hex_03.hex_5b.Def_BitcoinBackboneProb
import Definitions.hex_2a.hex_2c.Def_BitcoinBackbone
open BitcoinBackboneProb BitcoinBackbone
open MeasureTheory ProbabilityTheory
theorem solution {n t : ℕ} (ω : Trace n t) (lam L : ℕ)
    (base advParent : ℕ → ℕ → BitcoinBackbone.Chain) :
    (toExecution ω L base advParent).Typical lam ↔ TypicalTrunc ω lam L := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold toExecution; try unfold base; try unfold advParent; first | tauto | simp_all | grind | aesop)
