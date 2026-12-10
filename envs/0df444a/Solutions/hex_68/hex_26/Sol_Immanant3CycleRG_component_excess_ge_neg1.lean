-- Prove2me | solution 1 for Immanant3CycleRG.component_excess_ge_neg1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:58:47.445051+00:00
-- url     : https://prove2.me/submissions/175cfeff-8aa1-4273-90a5-6fbe6e5e7aac

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e) :
    -1 ≤ 3 * e - 2 * V := by
  omega
