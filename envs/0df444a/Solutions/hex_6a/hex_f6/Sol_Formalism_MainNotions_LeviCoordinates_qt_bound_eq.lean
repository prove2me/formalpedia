-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.qt_bound_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:36.380135+00:00
-- url     : https://prove2.me/submissions/e2927b87-7707-4f18-b2c3-7c48487dfe8d

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Theorems.hex_8f.hex_59.Thm_Formalism_MainNotions_LeviCoordinates_qt_finrank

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
theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] (h : Formalism.HermitianLatticesTheory.IsCMUnram E) (C : ℝ) :
    (C * Real.log (((|discr E| : ℤ) : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ E))) ^ Module.finrank ℚ E =
      (C * Real.log (|(discr E : ℝ)| ^ ((1 : ℝ) / (2 * (Formalism.HermitianLatticesTheory.fDeg E : ℝ))))) ^ (2 * Formalism.HermitianLatticesTheory.fDeg E) := by
  rw [qt_finrank E h]
  push_cast
  rfl
end Formalism.MainNotions.LeviCoordinates
