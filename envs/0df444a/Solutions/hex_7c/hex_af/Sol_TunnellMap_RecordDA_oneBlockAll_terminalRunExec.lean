-- Prove2me | solution 1 for TunnellMap.RecordDA.oneBlockAll_terminalRunExec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T17:31:51.81815+00:00
-- url     : https://prove2.me/submissions/5919365f-8cd0-4c10-922a-e52954b3a3ce

import Definitions.hex_b6.hex_0b.Def_TunnellMap_ComputableRoster
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_01.hex_82.Def_TunnellMap_ComputablePipeline
import Theorems.hex_45.hex_fa.Thm_TunnellMap_RecordDA_oneBlockAll_initial
import Theorems.hex_d6.hex_af.Thm_TunnellMap_RecordDA_oneBlockAll_run


set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (frames : FrameFamily n) :
    OneBlockAll frames (terminalRunExec frames) :=
  oneBlockAll_run frames (oneBlockAll_initial frames (sourceRosterExec n))
end TunnellMap.RecordDA
