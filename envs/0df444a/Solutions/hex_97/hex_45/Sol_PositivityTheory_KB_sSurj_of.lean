-- Prove2me | solution 1 for PositivityTheory.KB.sSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:47:48.228408+00:00
-- url     : https://prove2.me/submissions/1455bfbd-8289-4fa9-bc5e-024cabde7fdd

import Definitions.hex_22.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_LemForm
import Definitions.hex_b3.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SurjectivityCase_SSurjOf
import Theorems.hex_ac.hex_66.Thm_PositivityTheory_KB_JoinReconstruction_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : SPrime → SHecke → SHt → SPU → SMom → SWhit → SCen → SGap → SLoc → SMean → SInv → SSurj :=
  JoinReconstruction.key
end PositivityTheory.KB
