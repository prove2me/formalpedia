-- Prove2me | solution 1 for O3.ogmgObservation_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:05.016406+00:00
-- url     : https://prove2.me/submissions/a4b92f72-b411-4e83-9e69-3a1b7c3a8824

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution (cfg : OGMGExecutionConfig d) (i : ℕ) :
    (ogmgObservation cfg i).point = (ogmgState cfg i).current := rfl
end O3
