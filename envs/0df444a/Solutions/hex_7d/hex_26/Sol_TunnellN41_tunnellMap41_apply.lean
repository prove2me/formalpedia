-- Prove2me | solution 1 for TunnellN41.tunnellMap41_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:10:37.840124+00:00
-- url     : https://prove2.me/submissions/9c8f6134-c71b-48a8-ae4e-a3be84bf06cb

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution (p : BRep 41) :
    tunnellMap41 p =
      (aEquiv 41).symm
        (TunnellMap.Examples41.tunnellMapTotal41 (bEquiv 41 p)) := rfl
end TunnellN41
