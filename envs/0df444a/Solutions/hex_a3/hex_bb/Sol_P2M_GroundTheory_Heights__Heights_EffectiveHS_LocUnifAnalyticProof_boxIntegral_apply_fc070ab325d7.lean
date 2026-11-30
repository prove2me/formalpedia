-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_boxIntegral_apply_fc070ab325d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:20.495718+00:00
-- url     : https://prove2.me/submissions/812fcc81-ce8c-403d-b0ca-7ee9f318cbf0

import Mathlib
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_5d.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocUnifAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology Complex MeasureTheory Metric
open scoped Real
open GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
theorem _root_.solution {D : ℕ} (c : Fin D → ℂ) {r : ℝ} (hr : 0 ≤ r) (κ : C(torusSet c r, ℂ)) :
    boxIntegral c hr κ = ∫ θ in Icc (0 : Fin D → ℝ) (fun _ => 2 * π),
        κ ⟨torusMap c (fun _ => r) θ, torusMap_mem c hr θ⟩ := rfl
end GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof
