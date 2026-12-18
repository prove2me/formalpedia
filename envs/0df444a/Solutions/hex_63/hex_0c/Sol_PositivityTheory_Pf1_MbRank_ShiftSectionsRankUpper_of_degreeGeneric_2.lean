-- Prove2me | solution 2 for PositivityTheory.Pf1.MbRank.ShiftSectionsRankUpper.of_degreeGeneric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:34:46.829387+00:00
-- url     : https://prove2.me/submissions/267b9882-df6c-40db-aa6c-c6da3f2d4228

import Mathlib
import Definitions.hex_23.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoFinrankVeryAmple
import Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
import Definitions.hex_de.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiposTwist
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_9e.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatRank
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_a2.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_Development
import Definitions.hex_db.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfDegreeGeneric
import Theorems.hex_ae.hex_4a.Thm_PositivityTheory_Pf1_MbRank_ShiftSectionsRankB_of_degreeGeneric
import Theorems.hex_30.hex_39.Thm_PositivityTheory_Pf1_MbRank_ShiftSectionsRankUpper_of_B


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.MbRank
open MvPolynomial Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver chartRingOver)
open GlobalTheory.CompanionTheory.Hypotheses₂.NefVolume GroundTheory.Heights₂.Heights.ForSecondHalf
noncomputable section
namespace PositivityTheory.Pf1.MbRank
namespace ShiftSectionsRankUpper
theorem _root_.solution (hDG : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement) :
    ShiftSectionsRankUpper.Statement :=
  ShiftSectionsRankUpper.of_B (ShiftSectionsRankB.of_degreeGeneric hDG)
end ShiftSectionsRankUpper
end PositivityTheory.Pf1.MbRank
