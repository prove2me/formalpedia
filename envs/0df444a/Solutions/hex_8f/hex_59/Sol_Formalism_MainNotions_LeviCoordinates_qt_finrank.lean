-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.qt_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:27:02.558778+00:00
-- url     : https://prove2.me/submissions/34e3e833-17a4-4d18-99c7-4d33de58ebb3

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted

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
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] (h : Formalism.HermitianLatticesTheory.IsCMUnram E) :
    Module.finrank ℚ E = 2 * Formalism.HermitianLatticesTheory.fDeg E := by
  have := h.1
  have h1 := NumberField.IsTotallyComplex.finrank E
  have h2 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces E
  have h3 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank E
  unfold Formalism.HermitianLatticesTheory.fDeg
  omega
end Formalism.MainNotions.LeviCoordinates
