-- Prove2me | solution 1 for GlobalTheory.CellRed.continuous_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:15:45.897054+00:00
-- url     : https://prove2.me/submissions/fe7729e8-21c7-4c9d-a9fd-776c67e54d09

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellRed
variable {k r : ℕ}
namespace GlobalTheory.CellRed
theorem _root_.solution (a : MatKR k r) : Continuous (conjM a : Mt k r → Mt k r) :=
  (continuous_const.matrix_mul (continuous_id (X := MatKR k r))).matrix_mul continuous_const
end GlobalTheory.CellRed
