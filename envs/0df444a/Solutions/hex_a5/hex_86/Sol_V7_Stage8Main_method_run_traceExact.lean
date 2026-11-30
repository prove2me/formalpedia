-- Prove2me | solution 1 for V7.Stage8Main.method_run_traceExact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:03.136842+00:00
-- url     : https://prove2.me/submissions/46a8048b-af62-4f19-a476-c96b29536bc3

import Definitions.hex_3a.hex_55.Def_V7_Proofs_Stage8Main_Accounting
import Definitions.hex_d3.hex_c8.Def_V7_Proofs_Stage8Main_MainExecution
import Theorems.hex_9d.hex_d0.Thm_V7_Stage8Main_run_traceExact
import Theorems.hex_7a.hex_2e.Thm_O3_GuardedTrialMachine_run_traceExact
import Theorems.hex_59.hex_a5.Thm_O3_traceExact_nil


set_option autoImplicit true
open V7 V7.Stage8Main
namespace V7.Stage8Main
theorem _root_.solution (method : O3.FirstOrderMethod d)
    (oracle : PairOracle d) (input : O3.MethodInput d) {fuel : ℕ}
    {result : O3.RunResult d}
    (hrun : method.run oracle input fuel = some result) :
    TraceExact oracle result.queries := by
  exact run_traceExact method oracle (O3.traceExact_nil oracle) hrun
end V7.Stage8Main
