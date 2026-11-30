-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_aeval_map_rat_f04c84b1428f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:15.247319+00:00
-- url     : https://prove2.me/submissions/58358bb8-d9fb-4a78-83ce-e9e67670d7ed

import Mathlib
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_e1.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatPrimeDense
import Definitions.hex_d0.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNonvanishingDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace NonvanishingDense
theorem _root_.solution {σ : Type} (z : σ → ℂ) (g : MvPolynomial σ ℤ) :
    aeval z (map (Int.castRingHom ℚ) g) = eval z (map (Int.castRingHom ℂ) g) := by
  rw [aeval_def, eval₂_map, eval_map]
  congr 1
end NonvanishingDense
end GroundTheory.Heights₂.Heights.HilbertSamuel
