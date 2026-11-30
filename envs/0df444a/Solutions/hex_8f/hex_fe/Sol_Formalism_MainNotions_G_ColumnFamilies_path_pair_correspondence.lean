-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.path_pair_correspondence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:11:36.112413+00:00
-- url     : https://prove2.me/submissions/b0680c38-814b-4c8a-a54c-3310049a6935

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ff.hex_e1.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_FinalA
import Definitions.hex_3b.hex_54.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_RationalBitableauLatticeStatement
import Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
import Theorems.hex_e5.hex_7b.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_Top_lemmaA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.PathPairCorrespondence D := Formalism.InvariantFactorPaths.ColumnFamilies.Top.lemmaA
end Formalism.MainNotions.G.ColumnFamilies
