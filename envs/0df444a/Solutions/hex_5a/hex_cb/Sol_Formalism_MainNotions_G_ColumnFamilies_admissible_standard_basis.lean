-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.admissible_standard_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:04:10.988444+00:00
-- url     : https://prove2.me/submissions/5ee8c6f2-8055-4ea4-a0ef-993b8c1e017e

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ff.hex_e1.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_FinalA
import Definitions.hex_3b.hex_54.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_RationalBitableauLatticeStatement
import Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
import Theorems.hex_2e.hex_32.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_Top_sBasis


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.admB2 D := Formalism.InvariantFactorPaths.ColumnFamilies.Top.sBasis
end Formalism.MainNotions.G.ColumnFamilies
