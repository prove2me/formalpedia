-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.column_family_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:08:23.135188+00:00
-- url     : https://prove2.me/submissions/f4bc7a19-05c0-41b8-99c1-34d325011966

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ff.hex_e1.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_FinalA
import Definitions.hex_3b.hex_54.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_RationalBitableauLatticeStatement
import Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
import Theorems.hex_f9.hex_17.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_Top_closure_first_part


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.ColumnFamilyClosure D := by
  intro n _
  obtain ⟨h1, h2, h3⟩ := Formalism.InvariantFactorPaths.ColumnFamilies.Top.closure_first_part n
  refine ⟨fun M hc hA => ?_, fun M mu β hmu hS => ?_, fun M M' ε hε e he hM => ?_⟩
  · exact (h1 (br_toC M) hc hA).map br_cfOfC
  · exact (h2 (br_toC M) mu β hmu hS).map br_cfOfC
  · exact (h3 (br_toC M) (br_toC M') ε hε e he (hM.map br_cfToC)).map br_cfOfC
end Formalism.MainNotions.G.ColumnFamilies
