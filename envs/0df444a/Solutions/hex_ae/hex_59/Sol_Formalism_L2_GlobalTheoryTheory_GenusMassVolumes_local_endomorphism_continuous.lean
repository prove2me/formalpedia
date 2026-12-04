-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.local_endomorphism_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:57:38.295841+00:00
-- url     : https://prove2.me/submissions/12275a6b-1b96-42a8-bc4e-6a55bf3dbef0

import Definitions.hex_32.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocalEnd
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Theorems.hex_1c.hex_e3.Thm_local_endomorphism_homeomorph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution : ProGW.LocalEndHomeo := local_endomorphism_homeomorph
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
