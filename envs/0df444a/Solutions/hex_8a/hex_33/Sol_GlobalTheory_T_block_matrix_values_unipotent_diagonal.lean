-- Prove2me | solution 1 for GlobalTheory.T.block_matrix_values_unipotent_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:40:11.112766+00:00
-- url     : https://prove2.me/submissions/998576a8-4552-4cb3-bd57-6fa564f414b4

import Mathlib
import Definitions.hex_f9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonal
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonalStatement
import Theorems.hex_49.hex_5b.Thm_GlobalTheory_GamMul_val_uni_dg_shuf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (n o₁ o₂ p q : ℕ), (∀ X : Matrix (Fin p) (Fin q) R, (o₁ + p ≤ o₂ ∨ o₂ + q ≤ o₁) → (uni n o₁ o₂ X).val = 1 + put n o₁ o₂ X ∧ (uni n o₁ o₂ X)⁻¹.val = 1 - put n o₁ o₂ X) ∧ (∀ g : GL (Fin p) R, o₁ + p ≤ n → (dg n o₁ g).val = 1 - eye R n o₁ o₁ p + put n o₁ o₁ g.val ∧ (dg n o₁ g)⁻¹.val = 1 - eye R n o₁ o₁ p + put n o₁ o₁ g⁻¹.val) ∧ (p ≤ n → (shuf R n p).val = eye R n 0 p (n - p) + eye R n (n - p) 0 p ∧ (shuf R n p)⁻¹.val = eye R n p 0 (n - p) + eye R n 0 (n - p) p) := by
  first | exact @GlobalTheory.GamMul.val_uni_dg_shuf | exact GlobalTheory.GamMul.val_uni_dg_shuf | (intros; apply GlobalTheory.GamMul.val_uni_dg_shuf <;> assumption)
end _root_.GlobalTheory.T
