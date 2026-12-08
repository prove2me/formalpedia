-- Prove2me | solution 3 for BKAR.Forest.OrderedGrowth.branchPoint_cons_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:12:57.115574+00:00
-- url     : https://prove2.me/submissions/8cb2e67f-cee3-4090-8556-d16150816b15

import Definitions.hex_d3.hex_5e.Def_BKAR_OrderedParams
import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution {F F' G : Forest V} {e : Edge V}
    {order : List (Edge V)} (step : EdgeExtension F F' e)
    (tail : OrderedGrowth F' order G) (u : F.EdgeParam → ℝ) :
    (OrderedGrowth.cons step tail).branchPoint u [] =
      tail.branchPoint (step.extendParam u 0) [] := by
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
