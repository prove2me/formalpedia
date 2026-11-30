-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_inner_eventuallyEq_6cbd8e1f2ef6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:29:17.96273+00:00
-- url     : https://prove2.me/submissions/b311e9da-9123-42a1-8786-3576bdef63f7

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm
import Theorems.hex_b9.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_continuous_normSqSum_one_a8ad29ccd87a
import Theorems.hex_47.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtingerBar_pot_603eb0800715

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
namespace GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
theorem _root_.solution (z : Fin 1 → ℂ) (hz : normSqSum z < 1) :
    (fun w => wirtingerBar
        (fun v : Fin 1 → ℂ => ((-(1 / 2 * Real.log (1 - normSqSum v)) : ℝ) : ℂ)) 0 w)
      =ᶠ[𝓝 z] fun w => (2⁻¹ * (1 - normSqSum w)⁻¹ : ℝ) • w 0 := by
  filter_upwards [(isOpen_lt continuous_normSqSum_one continuous_const).mem_nhds hz] with w hw
  rw [wirtingerBar_pot w hw, Complex.real_smul]
end GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
