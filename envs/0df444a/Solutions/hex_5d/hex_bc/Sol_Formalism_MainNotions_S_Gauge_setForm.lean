-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.setForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:39:38.791418+00:00
-- url     : https://prove2.me/submissions/4edb624f-8a3c-49a6-b235-aca151fa15f7

import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_30.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfL
import Theorems.hex_0d.hex_de.Thm_Formalism_MainNotions_S_Gauge_setForm0
import Theorems.hex_24.hex_31.Thm_Formalism_MainNotions_S_Gauge_expSet_ball_eq_image
import Theorems.hex_f3.hex_33.Thm_Formalism_MainNotions_S_Gauge_gaugeU_eq
import Theorems.hex_d3.hex_81.Thm_Formalism_MainNotions_S_Gauge_tendsto_ratioAt_of_ball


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
theorem _root_.solution (ε : Fin n → Bool) : ∃ s : ℝ, 0 < s ∧ Set.InjOn (expC ε) (Metric.ball 0 s) ∧
    ∀ T : Set (EL ε), T ⊆ Metric.ball 0 s → MeasurableSet T →
      Formalism.REAL.muG ε (expC ε '' T) = ENNReal.ofReal (gaugeU ε) * ∫⁻ t in T, jd ε t := by
  obtain ⟨c, hc, s, hs, hinj, hT⟩ := setForm0 ε
  have hb : ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
      Formalism.REAL.muG ε (expSet ε (Metric.ball (0 : gLie ε) ρ)) = ENNReal.ofReal c * ∫⁻ t in Metric.ball (0 : EL ε) ρ, jd ε t := by
    intro ρ _ hρs
    rw [expSet_ball_eq_image]
    exact hT _ (Metric.ball_subset_ball hρs) measurableSet_ball
  have he := gaugeU_eq (tendsto_ratioAt_of_ball hc hs hb)
  rw [he]
  exact ⟨s, hs, hinj, hT⟩
end Formalism.MainNotions.S.Gauge
