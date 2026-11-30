-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.order_trace_self_dual
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:30:33.422746+00:00
-- url     : https://prove2.me/submissions/21c91a3b-5a17-4be4-b306-10b6c1c2db0a

import Definitions.hex_cc.hex_41.Def_RLT136_LibA

namespace RamanujanLiftTower136.Tower.TDu136
open RamanujanLiftTower136.Tower

theorem trace_dual (x : D) (h : ∀ k : Fin 4, ∃ z : OF, (z : F) = trd (orderBasis k * x)) :
    x ∈ orderLattice := by
  choose z hz using h
  apply mem_O_of_coords x (fun j => ∑ k, giO j k * z k)
  conv_lhs => rw [decompose x]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hz]; congr 1; exact (coe_giO j k).symm

end RamanujanLiftTower136.Tower.TDu136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ x : D, (∀ k : Fin 4, ∃ z : OF, (z : F) = trd (orderBasis k * x)) → x ∈ orderLattice :=
  RamanujanLiftTower136.Tower.TDu136.trace_dual
