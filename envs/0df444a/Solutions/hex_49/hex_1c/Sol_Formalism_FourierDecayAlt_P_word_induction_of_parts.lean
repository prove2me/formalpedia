-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.word_induction_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:33:23.503652+00:00
-- url     : https://prove2.me/submissions/5b57cb89-3c6e-4fa6-9c18-e6deb1dd7fee

import Definitions.hex_f9.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordInductionOfPartsHolds
import Definitions.hex_80.hex_77.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WordInd
import Theorems.hex_bc.hex_6b.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_word_induction_of_parts_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : LevelPointCoordinates.WordIndOfParts := LevelPointCoordinates.WordIndPf.word_induction_of_parts_holds
end Formalism.FourierDecayAlt.P
