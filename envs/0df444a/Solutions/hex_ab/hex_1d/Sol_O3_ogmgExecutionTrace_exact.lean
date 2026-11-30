-- Prove2me | solution 1 for O3.ogmgExecutionTrace_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:47.512559+00:00
-- url     : https://prove2.me/submissions/adde55e3-252b-4467-8839-34b1db37f28a

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Theorems.hex_58.hex_12.Thm_O3_finiteDataOGMGTrace_exact


set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution (cfg : OGMGExecutionConfig d) :
    TraceExact cfg.oracle (ogmgExecutionTrace cfg) := by
  exact finiteDataOGMGTrace_exact cfg.oracle (ogmgNewIterates cfg)
    (ogmgV cfg cfg.horizon)
end O3
