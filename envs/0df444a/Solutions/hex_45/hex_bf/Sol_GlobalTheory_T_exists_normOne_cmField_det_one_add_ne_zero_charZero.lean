-- Prove2me | solution 1 for GlobalTheory.T.exists_normOne_cmField_det_one_add_ne_zero_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:28:39.320321+00:00
-- url     : https://prove2.me/submissions/95d1b010-3d3a-4366-a995-e98db5615230

import Mathlib
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormOneCmFieldDetOneAddNeZeroCharZero
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormOneCmFieldDetOneAddNeZeroCharZeroStatement
import Theorems.hex_73.hex_41.Thm_GlobalTheory_CMScalar_exists_unit_norm_one_det_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (K : Type) [Field K] [CharZero K] (n : ℕ) (M : (L →+* K) → Matrix (Fin n) (Fin n) K), ∃ u : L, u * (IsCMField.complexConj L : L →+* L) u = 1 ∧ ∀ σ : L →+* K, (1 + σ u • M σ).det ≠ 0 := by
  first | exact @GlobalTheory.CMScalar.exists_unit_norm_one_det_ne_zero | exact GlobalTheory.CMScalar.exists_unit_norm_one_det_ne_zero | (intros; apply GlobalTheory.CMScalar.exists_unit_norm_one_det_ne_zero <;> assumption)
end _root_.GlobalTheory.T
