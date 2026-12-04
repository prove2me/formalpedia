-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.walk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:49:22.142574+00:00
-- url     : https://prove2.me/submissions/bbfdb0e5-4ca9-48fe-bd8e-afb3c1fb1f2c

import Definitions.hex_d8.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionUnitaryShift
import Definitions.hex_50.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDec
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
import Definitions.hex_00.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_DecompositionExistenceHolds
import Theorems.hex_5e.hex_b7.Thm_PositivityTheory_RgHe_Dec_occurrence_of_walk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
namespace PositivityTheory.RgHe.Dec
theorem _root_.solution : StepL → StepM → Base → Occ := occurrence_of_walk
end PositivityTheory.RgHe.Dec
