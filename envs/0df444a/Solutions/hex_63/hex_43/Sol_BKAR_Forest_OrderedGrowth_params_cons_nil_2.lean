-- Prove2me | solution 2 for BKAR.Forest.OrderedGrowth.params_cons_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:37.72352+00:00
-- url     : https://prove2.me/submissions/e080e241-b3ba-4663-b1e2-6e4601574860

import Mathlib
import Definitions.hex_d6.hex_33.Def_BKAR_OrderedSimplex
import Definitions.hex_d3.hex_5e.Def_BKAR_OrderedParams
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution {F F' G : Forest V} {e : Edge V}
    {order : List (Edge V)} (step : EdgeExtension F F' e)
    (tail : OrderedGrowth F' order G) (u : F.EdgeParam → ℝ) :
    (OrderedGrowth.cons step tail).params u [] =
      tail.params (step.extendParam u 0) [] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold OrderedGrowth.cons; try unfold step; try unfold tail; first | rfl | simp_all | ring | omega | grind | aesop)
