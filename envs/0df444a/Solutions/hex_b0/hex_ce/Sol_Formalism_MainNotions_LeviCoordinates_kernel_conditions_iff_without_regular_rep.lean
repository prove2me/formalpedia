-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.kernel_conditions_iff_without_regular_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:40:12.571419+00:00
-- url     : https://prove2.me/submissions/778445bf-633f-4d5c-99a0-eacd62717b09

import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_83.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrRightOfFinite
import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
import Theorems.hex_32.hex_25.Thm_Formalism_MainNotions_LeviCoordinates_regularRep_measurable_of_finite_volume
import Theorems.hex_ce.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_RegData_of_HypB
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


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
theorem _root_.solution (n₀ : ℕ) (A C cb c₁ A₂ cε C₁ : ℝ) :
    StepsC'' n₀ A C cb c₁ A₂ cε C₁ ↔ KernelDiagonalVolumeModulusConditions n₀ A C cb c₁ A₂ cε C₁ :=
  ⟨fun h X hX => (h X hX).2, fun h X hX =>
    ⟨regularRep_measurable_of_finite_volume X (RegData_of_HypB X hX.1) (h X hX).2.1, h X hX⟩⟩
end Formalism.MainNotions.LeviCoordinates
