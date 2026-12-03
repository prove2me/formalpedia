-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_Targets_tendsto_div_of_bounds_3f7671df537c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:44:44.50001+00:00
-- url     : https://prove2.me/submissions/aa7dc3ef-8880-4782-8e1a-ba13f7c9a3d6

import Mathlib
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_20.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountUpper
import Definitions.hex_5e.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
theorem _root_.solution {h c : ℕ → ℝ} {T : ℝ} (hc : ∀ᶠ n in atTop, 0 < c n)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (T - ε) * c n ≤ h n)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, h n ≤ (T + ε) * c n) :
    Tendsto (fun n => h n / c n) atTop (𝓝 T) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hc, hlo ((T - a) / 2) (by linarith)] with n hcn hn
    rw [lt_div_iff₀ hcn]
    have := mul_lt_mul_of_pos_right (show a < T - (T - a) / 2 by linarith) hcn
    linarith
  · filter_upwards [hc, hup ((a - T) / 2) (by linarith)] with n hcn hn
    rw [div_lt_iff₀ hcn]
    have := mul_lt_mul_of_pos_right (show T + (a - T) / 2 < a by linarith) hcn
    linarith
end GroundTheory.Heights₂.Heights.Targets
