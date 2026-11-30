-- Prove2me | solution 1 for TunnellMap.RecordDA.runWithTrace_run
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:33:03.921417+00:00
-- url     : https://prove2.me/submissions/211e31e6-f117-48c1-82c7-52717a2fccfd

import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Theorems.hex_41.hex_18.Thm_TunnellMap_RecordDA_runWithTrace_fst
import Theorems.hex_f6.hex_54.Thm_TunnellMap_RecordDA_runK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (hn : 0 ≤ n) (frames : FrameFamily n) (fuel : ℕ)
    (E : DARun n) (hgen : GenStarted E)
    (hstop : (stepK frames (runK frames fuel E)).isNone = true) :
    (runWithTrace frames fuel E).1 = run frames E := by
  rw [runWithTrace_fst, runK_eq hn frames fuel E hgen hstop]
end TunnellMap.RecordDA
