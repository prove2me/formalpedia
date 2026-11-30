-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GMon.isBigO_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:50.876679+00:00
-- url     : https://prove2.me/submissions/538f0051-7d85-4d50-834c-d666f60f0178

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Theorems.hex_d4.hex_9d.Thm_PositivityTheory_UnitarySelfGeneration_GMon_analyticAt_update_left
import Theorems.hex_03.hex_a5.Thm_PositivityTheory_UnitarySelfGeneration_GMon_norm_sub_update

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}
namespace PositivityTheory.UnitarySelfGeneration.GMon
theorem _root_.solution {G : (Fin e → ℂ) → ℂ} {b : Fin e → ℂ} (i : Fin e) (hG : AnalyticAt ℂ G b) (hb : b i = 0)
    (h0 : ∀ᶠ z in 𝓝 b, z i = 0 → G z = 0) : ∃ C : ℝ, ∀ᶠ z in 𝓝 b, ‖G z‖ ≤ C * ‖z i‖ := by
  obtain ⟨C, t, ht, hL⟩ := (hG.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hu : Tendsto (fun w : Fin e → ℂ => Function.update w i 0) (𝓝 b) (𝓝 b) := by
    have := (analyticAt_update_left i 0 b).continuousAt
    rw [ContinuousAt] at this
    rwa [← hb, Function.update_eq_self, hb] at this
  refine ⟨C, ?_⟩
  filter_upwards [ht, hu.eventually ht, hu.eventually h0] with z h1 h2 h3
  have h4 := hL.norm_sub_le h1 h2
  rw [h3 (by simp), sub_zero] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (norm_sub_update z i) C.2)
end PositivityTheory.UnitarySelfGeneration.GMon
