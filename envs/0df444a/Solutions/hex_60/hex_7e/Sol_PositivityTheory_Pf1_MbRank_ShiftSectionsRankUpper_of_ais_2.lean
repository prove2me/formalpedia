-- Prove2me | solution 2 for PositivityTheory.Pf1.MbRank.ShiftSectionsRankUpper.of_ais
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:51:19.598118+00:00
-- url     : https://prove2.me/submissions/05e01d79-a46e-4252-9405-4568f09f55cd

import Mathlib
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_db.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfDegreeGeneric
import Definitions.hex_d5.hex_b6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfUpper
import Definitions.hex_2a.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfAis
import Theorems.hex_d2.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degreeGeneric_of_degree
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Giv_degree_of_system
import Theorems.hex_ae.hex_4a.Thm_PositivityTheory_Pf1_MbRank_ShiftSectionsRankB_of_degreeGeneric
import Theorems.hex_63.hex_0c.Thm_PositivityTheory_Pf1_MbRank_ShiftSectionsRankUpper_of_degreeGeneric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.MbRank
open GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PositivityTheory.Pf1.MbRank
namespace ShiftSectionsRankUpper
theorem _root_.solution (hAIS : ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement) :
    ShiftSectionsRankUpper.Statement :=
  ShiftSectionsRankUpper.of_degreeGeneric
    (GlobalTheory.CompanionTheory.Ar.Giv.degreeGeneric_of_degree (GlobalTheory.CompanionTheory.Ar.Giv.degree_of_system hAIS))
end ShiftSectionsRankUpper
end PositivityTheory.Pf1.MbRank
