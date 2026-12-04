-- Prove2me | solution 1 for CompanionTheory.Lime.BM.uniqGap_of_bmu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:24.7003+00:00
-- url     : https://prove2.me/submissions/e98fd18c-e950-4a75-b983-7ef914e2f04c

import Definitions.hex_f6.hex_21.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_WuFinal
import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Definitions.hex_43.hex_86.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSchurOfDec
import Definitions.hex_51.hex_1d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfUniqGap
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_6f.hex_12.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_UniqGapOfBmu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
namespace CompanionTheory.Lime.BM
theorem _root_.solution (h : CompanionTheory.Bmu.BesselMapUniqGap) : UniqGap := h
end CompanionTheory.Lime.BM
