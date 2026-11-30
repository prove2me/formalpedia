-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_fderiv_comp_coord_zero_b0758a840c64
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:38:55.66906+00:00
-- url     : https://prove2.me/submissions/fbe2b713-9be9-4ee7-8bac-53d389942311

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_e2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PCompactPairCurveForm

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
open MeasureTheory
open scoped ComplexConjugate
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (h : ℂ → ℂ) (z : Fin 1 → ℂ) (hh : DifferentiableAt ℝ h (z 0))
    (v : Fin 1 → ℂ) :
    fderiv ℝ (fun w : Fin 1 → ℂ => h (w 0)) z v = fderiv ℝ h (z 0) (v 0) := by
  have := hh.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 1 => ℂ) 0 z)
  rw [show (fun w : Fin 1 → ℂ => h (w 0)) = h ∘ fun f => f 0 from rfl, this.fderiv]
  rfl
end GroundTheory.Heights₂.Heights.FlagBundles
