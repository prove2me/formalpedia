-- Prove2me | solution 1 for GlobalTheory.GamMul.BlockId.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:02:39.517867+00:00
-- url     : https://prove2.me/submissions/f3fa8bde-4380-486f-a3f3-495fd4f5275f

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonalStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivialStatement
import Definitions.hex_73.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockConjUnipotentStatement
import Definitions.hex_1f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicBlockDecompositionEmbed
import Theorems.hex_9c.hex_63.Thm_GlobalTheory_GamMul_BlockId_dg_dg
import Theorems.hex_1c.hex_57.Thm_GlobalTheory_GamMul_BlockId_dg_uni
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4f.hex_d8.Thm_GlobalTheory_T_block_unipotent_det_one_and_trivial
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_T_diagonal_block_conj_unipotent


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
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.BlockId
namespace GlobalTheory.GamMul.BlockId
theorem _root_.solution : ∀ (R : Type) [CommRing R] (n m m₁ m₂ : ℕ), m₁ + m₂ = m → m ≤ n → ∀ (a : GL (Fin m₁) R) (b : GL (Fin m₂) R) (x : Matrix (Fin m₂) (Fin m₁) R), dg n 0 (dg m 0 a * dg m m₁ b * uni m m₁ 0 x) = dg n 0 a * uni n m₁ 0 (b.val * x) * dg n m₁ b := by
  intro R _ n m m₁ m₂ hm hmn a b x
  have hmul := ((GlobalTheory.T.block_unipotent_det_one_and_trivial R n 0 0 m m).2.2.2.2.1 (by omega)).1
  rw [hmul, hmul, dg_dg n m 0 m₁ hmn (by omega), dg_dg n m m₁ m₂ hmn (by omega),
    dg_uni n m m₁ 0 m₂ m₁ hmn (by omega) (by omega) (Or.inr (by omega))]
  have hc := ((GlobalTheory.T.diagonal_block_conj_unipotent R n m₁ 0 m₂ m₁ (Or.inr (by omega)) (by omega) (by omega)).1 b x)
  rw [mul_assoc, hc, ← mul_assoc]
end GlobalTheory.GamMul.BlockId
