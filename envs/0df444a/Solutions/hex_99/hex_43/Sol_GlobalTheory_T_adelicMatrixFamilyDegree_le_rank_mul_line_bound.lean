-- Prove2me | solution 1 for GlobalTheory.T.adelicMatrixFamilyDegree_le_rank_mul_line_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:21:15.113794+00:00
-- url     : https://prove2.me/submissions/111be5a7-fcd0-494e-b1a4-d53a1c847cb4

import Mathlib
import Definitions.hex_ba.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixFamilyDegreeLeRankMulLineBound
import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_f4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixFamilyDegreeLeRankMulLineBoundStatement
import Theorems.hex_41.hex_9c.Thm_GlobalTheory_Nef_deg_le_rank_mul_of_linesLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (r : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F → ∀ g : Place k F → Matrix (Fin r) (Fin r) F, admitted g → ∀ b : ℝ, LinesLE g b → (deg g : ℝ) ≤ r * b := by
  first | exact @GlobalTheory.Nef.deg_le_rank_mul_of_linesLE | exact GlobalTheory.Nef.deg_le_rank_mul_of_linesLE | (intros; apply GlobalTheory.Nef.deg_le_rank_mul_of_linesLE <;> assumption)
end _root_.GlobalTheory.T
