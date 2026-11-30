-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.integrable_one_place_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:32.689704+00:00
-- url     : https://prove2.me/submissions/29ad6597-2756-4c4c-99d3-3b41881711d1

import Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Definitions.hex_f3.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjDensUpper
import Definitions.hex_d4.hex_39.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OperatorExistsOfUnitaryContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hloc : LocalProjectorRealPlace D) : MatrixCoefficientIntegrable D :=
  fun n ε lam hlam H _ _ _ σ hDS w hw h hg hh => (hloc n ε lam hlam H σ hDS w hw h hg hh).1
end Formalism.MainNotions.LeviCoordinates
