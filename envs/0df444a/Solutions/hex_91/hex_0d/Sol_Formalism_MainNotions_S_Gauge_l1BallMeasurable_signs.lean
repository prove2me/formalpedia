-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.l1BallMeasurable_signs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:49:47.154444+00:00
-- url     : https://prove2.me/submissions/f1297108-9988-44a0-976e-38b936e4d75c

import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_30.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfL
import Theorems.hex_5d.hex_bc.Thm_Formalism_MainNotions_S_Gauge_setForm
import Theorems.hex_05.hex_f6.Thm_Formalism_MainNotions_S_Gauge_l1B_subset_ball_two_mul
import Theorems.hex_88.hex_d4.Thm_Formalism_MainNotions_S_Gauge_isOpen_l1B
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_f2.hex_5b.Thm_Formalism_MainNotions_S_Gauge_continuous_expCG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) : L1BallMeasurable ε := by
  obtain ⟨s, hs, hinj, -⟩ := setForm ε
  refine ⟨s / 2, by linarith, fun r hr => ?_⟩
  have hsub : l1B ε r ⊆ Metric.ball 0 s := (l1B_subset_ball_two_mul ε r).trans (Metric.ball_subset_ball (by linarith))
  exact (isOpen_l1B ε r).measurableSet.image_of_continuousOn_injOn (continuous_expCG ε).continuousOn (hinj.mono hsub)
end Formalism.MainNotions.S.Gauge
