-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PivotInvDiag_adjugate_last_last_a83b68546b0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:42.560938+00:00
-- url     : https://prove2.me/submissions/5b957c90-79b2-47ed-9638-7b2144808c5b

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_11.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_StatementsCusp
import Definitions.hex_13.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_TransposeEqOfPosSemidef
import Definitions.hex_2f.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PPivotInvDiag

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
open Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.PivotInvDiag
namespace GroundTheory.Heights₂.Heights.PivotInvDiag
theorem _root_.solution {d : ℕ} (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    S.adjugate (Fin.last d) (Fin.last d) = (S.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
  have : ((-1 : ℝ)) ^ ((Fin.last d : ℕ) + (Fin.last d : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rw [this, one_mul]
end GroundTheory.Heights₂.Heights.PivotInvDiag
