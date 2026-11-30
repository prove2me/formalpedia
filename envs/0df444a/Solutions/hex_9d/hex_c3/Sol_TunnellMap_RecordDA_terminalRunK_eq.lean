-- Prove2me | solution 1 for TunnellMap.RecordDA.terminalRunK_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:33:02.645851+00:00
-- url     : https://prove2.me/submissions/d9ab8b1b-c87d-47be-895e-808343854bed

import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Definitions.hex_4e.hex_6b.Def_TunnellMap_ComputableFullMap
import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Theorems.hex_c1.hex_6f.Thm_TunnellMap_RecordDA_framesExecK_eq
import Theorems.hex_1f.hex_0e.Thm_TunnellMap_RecordDA_genStarted_initial
import Theorems.hex_f6.hex_54.Thm_TunnellMap_RecordDA_runK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (hn : 0 ≤ n) (hsq : Squarefree n) (fuel : ℕ)
    (hfuel : FuelSuffices hsq fuel) :
    terminalRunK hsq fuel = terminalRunExec (framesExec hsq) := by
  rw [terminalRunK, runK_eq hn _ fuel _ (genStarted_initial _) hfuel,
    terminalRunExec, framesExecK_eq]
end TunnellMap.RecordDA
