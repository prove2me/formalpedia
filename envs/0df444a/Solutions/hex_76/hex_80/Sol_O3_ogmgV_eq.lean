-- Prove2me | solution 1 for O3.ogmgV_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:06.220473+00:00
-- url     : https://prove2.me/submissions/168d3e2a-373c-45c5-b4d2-1ea0530cd768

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
    ogmgV cfg i = (ogmgState cfg i).current - cfg.M⁻¹ • ogmgGradient cfg i := rfl
end O3
