-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_measurePreserving_coords_390d830d4800
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:45:45.76052+00:00
-- url     : https://prove2.me/submissions/9a154506-e4bf-4b34-8879-060fbf5ba7c3

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereLongitudeCoordinates
theorem _root_.solution :
    MeasurePreserving (fun y : ℝ × (ℝ × ℝ) => (!₂[y.2.1, y.2.2, y.1] : E3)) := by
  have h := (PiLp.volume_preserving_toLp (Fin 3)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ).symm))
  convert h using 1
  all_goals first
    | exact Measure.volume_eq_prod _ _
    | (funext y; ext i; fin_cases i <;> rfl)
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles
