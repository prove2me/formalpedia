-- Prove2me | solution 1 for GlobalTheory.T.isTwoSidedHaar_of_leftInvariant_probability_compactUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:41:56.839192+00:00
-- url     : https://prove2.me/submissions/306f8363-f611-4207-a94f-6f424964b46f

import Mathlib
import Definitions.hex_59.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTwoSidedHaarOfLeftInvariantProbabilityCompact
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_f6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTwoSidedHaarOfLeftInvariantProbabilityCompactUStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_e7.hex_cc.Thm_GlobalTheory_ThA_haarW_twoSided_of_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μ : Measure (Mt k r)), inWb k r z → 0 < Tz k r z → Formalism.MainNotions.S.IsHaarOn (UWset k r z) μ → μ Set.univ = 1 → B.IsHaarOn (UWset k r z) μ := by
  first | exact @GlobalTheory.ThA.haarW_twoSided_of_left | exact GlobalTheory.ThA.haarW_twoSided_of_left | (intros; apply GlobalTheory.ThA.haarW_twoSided_of_left <;> assumption)
end _root_.GlobalTheory.T
