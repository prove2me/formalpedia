-- Prove2me | solution 1 for FourierJacobi.Analysis.summable_norm_i1r8b_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:28:16.167322+00:00
-- url     : https://prove2.me/submissions/3c98f6fd-794d-46ab-90e1-da03951efc6b

import Definitions.hex_2f.hex_c5.Def_FourierJacobi_Analysis_MasterSeries
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
import Theorems.hex_99.hex_0a.Thm_FourierJacobi_Analysis_i1_summable_norm_two_geometric
import Theorems.hex_dd.hex_9c.Thm_FourierJacobi_Analysis_i1r8b_reindexed

set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FourierJacobi.Analysis
theorem _root_.solution (t d U V T : ℂ)  
    (h0 : ‖T * V * t / d‖ < 1)
    (h1 : ‖(T * V) ^ 2 * t ^ 2‖ < 1) :
    Summable (fun p : I1R8BRow => ‖i1Raw t d U V T p.val 0‖) := by
  apply i1r8bEquiv.summable_iff.mp
  convert i1_summable_norm_two_geometric
    ((1 - t ^ 2) ^ 3 * (T * U)) (T * V * t / d) ((T * V) ^ 2 * t ^ 2)
    h0 h1 using 1
  exact funext fun n => congrArg norm
    (i1r8b_reindexed t d U V T n)
end FourierJacobi.Analysis
