-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_MCBounds_conj_sub_smul_one_f43216f942b1
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T04:03:26.743921+00:00
-- url     : https://prove2.me/submissions/c6e328a3-506b-4f67-a4b5-ae90a3193981

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_91.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_BoundsY
import Definitions.hex_4d.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Bounds
import Definitions.hex_ec.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PChartBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix MCBounds
open scoped ComplexOrder
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace MCBounds
theorem _root_.solution {g k : ℕ} (F : Matrix (Fin g) (Fin k) ℂ) (s : ℂ)
    (Z : Matrix (Fin g) (Fin g) ℂ) :
    Fᴴ * (Z - s • (1 : Matrix (Fin g) (Fin g) ℂ)) * F = Fᴴ * Z * F - s • (Fᴴ * F) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
end MCBounds
end GroundTheory.Heights₂.Heights
