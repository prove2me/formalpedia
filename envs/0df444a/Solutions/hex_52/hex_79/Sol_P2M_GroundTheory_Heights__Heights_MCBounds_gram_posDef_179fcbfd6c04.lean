-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_MCBounds_gram_posDef_179fcbfd6c04
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T04:40:14.565566+00:00
-- url     : https://prove2.me/submissions/5bf69b15-ba99-4aee-b741-3a8d9211f6aa

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_91.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_BoundsY
import Definitions.hex_4d.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Bounds
import Theorems.hex_54.hex_69.Thm_P2M_GroundTheory_Heights__Heights_MCBounds_injective_of_rank_3ea88de2b0c7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.MCBounds
open Matrix
open scoped ComplexOrder
noncomputable section
variable (D : PeriodChartData)
namespace GroundTheory.Heights₂.Heights.MCBounds
theorem _root_.solution {g rk : ℕ} (F : Matrix (Fin g) (Fin rk) ℂ) (h : F.rank = rk) :
    (Fᴴ * F).PosDef :=
  PosDef.conjTranspose_mul_self F (injective_of_rank F h)
end GroundTheory.Heights₂.Heights.MCBounds
