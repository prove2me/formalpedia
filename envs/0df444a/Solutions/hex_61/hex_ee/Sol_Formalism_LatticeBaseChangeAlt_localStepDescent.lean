-- Prove2me | solution 1 for Formalism.LatticeBaseChangeAlt.localStepDescent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T12:22:55.794139+00:00
-- url     : https://prove2.me/submissions/2726a338-ea56-43d8-a769-f0ec63324ffb

import Definitions.hex_b7.hex_bf.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LatticeDescent
import Definitions.hex_79.hex_8e.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LinearIndependentOfIsBaseChange
import Definitions.hex_c7.hex_dd.Def_Formalism_FilteredPoleLength_LocalDescentLevels_ExistsSmulMemOfMemSpan
import Definitions.hex_00.hex_1c.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LatticeIndexBis
import Definitions.hex_7d.hex_54.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepDescent
import Theorems.hex_d0.hex_d3.Thm_Formalism_LatticeBaseChangeAlt_finrank_span_image_alt
import Theorems.hex_77.hex_af.Thm_Formalism_LatticeBaseChangeAlt_index_baseChange_lattice
import Theorems.hex_6b.hex_41.Thm_Formalism_LatticeBaseChangeAlt_inter_baseChange_lattice
import Theorems.hex_ba.hex_a4.Thm_Formalism_LatticeBaseChangeAlt_localStepDescent_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LatticeBaseChangeAlt
namespace Formalism.LatticeBaseChangeAlt
theorem _root_.solution : LocalStepDescent :=
  localStepDescent_of finrank_span_image_alt inter_baseChange_lattice index_baseChange_lattice
end Formalism.LatticeBaseChangeAlt
