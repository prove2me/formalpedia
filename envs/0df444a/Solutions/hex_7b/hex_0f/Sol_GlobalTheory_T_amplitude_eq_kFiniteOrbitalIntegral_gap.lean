-- Prove2me | solution 1 for GlobalTheory.T.amplitude_eq_kFiniteOrbitalIntegral_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:33:20.18029+00:00
-- url     : https://prove2.me/submissions/0d1c434d-6038-4c29-a1ef-7e9f03d89daf

import Mathlib
import Definitions.hex_26.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqKFiniteOrbitalIntegralGap
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_da.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqKFiniteOrbitalIntegralGapStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_1f.hex_e2.Thm_GlobalTheory_AmpOrbGap_ampKF
import Theorems.hex_14.hex_4c.Thm_GlobalTheory_AmpOrb_ampKF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.GapIn.Hyp → GlobalTheory.GapIn.AmpKF0 := by
  first | exact @GlobalTheory.AmpOrbGap.ampKF | exact GlobalTheory.AmpOrbGap.ampKF | (intros; apply GlobalTheory.AmpOrbGap.ampKF <;> assumption)
end _root_.GlobalTheory.T
