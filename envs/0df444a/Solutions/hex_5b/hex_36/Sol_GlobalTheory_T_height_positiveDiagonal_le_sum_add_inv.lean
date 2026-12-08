-- Prove2me | solution 1 for GlobalTheory.T.height_positiveDiagonal_le_sum_add_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:59:20.444433+00:00
-- url     : https://prove2.me/submissions/292762b1-2908-42c9-8c4c-dc23cbb46ea2

import Mathlib
import Definitions.hex_d4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightPositiveDiagonalLeSumAddInv
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_4c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightPositiveDiagonalLeSumAddInvStatement
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_63.hex_16.Thm_GlobalTheory_height_diagonal_le_sum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (r : Fin a → ℝ) (d : GL (Fin a) (Cinf E)), (∀ i, 0 < r i) → d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) → height d ≤ 1 + ∑ i, r i + ∑ i, (r i)⁻¹ := by
  first | exact @GlobalTheory.height_diagonal_le_sum | exact GlobalTheory.height_diagonal_le_sum | (intros; apply GlobalTheory.height_diagonal_le_sum <;> assumption)
end _root_.GlobalTheory.T
