-- Prove2me | solution 1 for GlobalTheory.T.heckeStableCongruence_conj_diamondMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:31:23.854942+00:00
-- url     : https://prove2.me/submissions/0162f677-176d-47a0-a76b-ebcded8898f2

import Mathlib
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrix
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Theorems.hex_8e.hex_ce.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_conj_diamond


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.StabHecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l d : ℕ) (σ : SL(2, ℤ)) (r : Matrix (Fin 2) (Fin 2) ℤ), IsDiam N l d σ → PP N l r → PP N l ((σ : Matrix (Fin 2) (Fin 2) ℤ) * r * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  first | exact @GlobalTheory.KZ.StabHecke.congruenceCondition_conj_diamond | exact GlobalTheory.KZ.StabHecke.congruenceCondition_conj_diamond | (intros; apply GlobalTheory.KZ.StabHecke.congruenceCondition_conj_diamond <;> assumption)
end _root_.GlobalTheory.T
