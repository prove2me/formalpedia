-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.regularRep_isometric_weaklyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:17:36.742377+00:00
-- url     : https://prove2.me/submissions/36cb21a4-e395-4d2f-95c4-f90d700677b6

import Definitions.hex_1f.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnimodF
import Definitions.hex_b1.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrExistsMeasRep
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_9d.hex_bb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrsSecondCountableAbs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Theorems.hex_f4.hex_5e.Thm_Formalism_MainNotions_LeviCoordinates_rightRegular_isometric_multiplicative
import Theorems.hex_80.hex_e7.Thm_Formalism_MainNotions_LeviCoordinates_regular_rep_coeff_measurable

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
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) (hu : UnimodA X) : X.RegRep :=
  ⟨(rightRegular_isometric_multiplicative X hd hu).2.2, fun x y => (regular_rep_coeff_measurable X hd hu x y).aestronglyMeasurable⟩
end Formalism.MainNotions.LeviCoordinates
