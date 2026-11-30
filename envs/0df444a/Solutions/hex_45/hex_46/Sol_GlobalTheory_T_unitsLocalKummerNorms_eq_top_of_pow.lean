-- Prove2me | solution 1 for GlobalTheory.T.unitsLocalKummerNorms_eq_top_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:04.399431+00:00
-- url     : https://prove2.me/submissions/a3e17423-f9b5-4697-858b-5eef26a32a6e

import Mathlib
import Definitions.hex_fb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalKummerNormsEqTopOfPow
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalKummerNormsEqTopOfPowStatement
import Theorems.hex_0f.hex_9e.Thm_GlobalTheory_CNorm_kNorm_eq_top_of_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F L : Type) [Field F] [Field L] [CharZero L] (φ : F →+* L) (δ : F) (r : L), 0 < p → δ ≠ 0 → r ^ p = φ δ → kNorm p φ δ = ⊤ := by
  first | exact @GlobalTheory.CNorm.kNorm_eq_top_of_pow | exact GlobalTheory.CNorm.kNorm_eq_top_of_pow | (intros; apply GlobalTheory.CNorm.kNorm_eq_top_of_pow <;> assumption)
end _root_.GlobalTheory.T
