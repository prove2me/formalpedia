-- Prove2me | solution 1 for TunnellMap.RecordDA.residualMapExecK_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:41:39.112876+00:00
-- url     : https://prove2.me/submissions/03887b31-22ec-4ee3-af7b-89e740598f6f

import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Definitions.hex_4e.hex_6b.Def_TunnellMap_ComputableFullMap
import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Theorems.hex_9d.hex_c3.Thm_TunnellMap_RecordDA_terminalRunK_eq

set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (hn : 0 ≤ n) (hnpos : 0 < n) (hsq : Squarefree n)
    (fallback : AResidual n) (fuel : ℕ) (hfuel : FuelSuffices hsq fuel)
    (x : BResidual n) :
    residualMapExecK hnpos hsq fallback fuel x =
      residualMapExec hnpos hsq fallback x := by
  rw [residualMapExecK, residualMapExec, terminalRunK_eq hn hsq fuel hfuel]
  rfl
end TunnellMap.RecordDA
