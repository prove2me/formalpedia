-- Prove2me | solution 1 for TunnellMap.RecordDA.runWithTrace_terminalRunExec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:41:14.006596+00:00
-- url     : https://prove2.me/submissions/5383e44a-f715-4aee-8dee-a5db3f320ff2

import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Theorems.hex_62.hex_6e.Thm_TunnellMap_RecordDA_runWithTrace_run
import Theorems.hex_c1.hex_6f.Thm_TunnellMap_RecordDA_framesExecK_eq
import Theorems.hex_1f.hex_0e.Thm_TunnellMap_RecordDA_genStarted_initial


set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (hn : 0 ≤ n) (hsq : Squarefree n)
    (fuel : ℕ)
    (hstop : (stepK (framesExecK hsq)
      (runK (framesExecK hsq) fuel
        (DARun.initial (sourceRosterExec n)))).isNone = true) :
    (runWithTrace (framesExecK hsq) fuel
        (DARun.initial (sourceRosterExec n))).1 =
      terminalRunExec (framesExec hsq) := by
  rw [runWithTrace_run hn _ fuel _ (genStarted_initial _) hstop, terminalRunExec,
    framesExecK_eq]
end TunnellMap.RecordDA
