-- Prove2me | solution 1 for O3.ogmgExecutionTrace_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:02.471066+00:00
-- url     : https://prove2.me/submissions/f01ffdb5-6f82-431b-a470-9f4cca617416

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length



set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution (cfg : OGMGExecutionConfig d) :
    (ogmgExecutionTrace cfg).length = cfg.horizon + 1 := by
  exact finiteDataOGMGTrace_length cfg.oracle (ogmgNewIterates cfg)
    (ogmgV cfg cfg.horizon)
end O3
