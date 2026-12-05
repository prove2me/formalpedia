-- Prove2me | solution 1 for GlobalTheory.T.unitaryBorel_eq_diagonal_mul_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:05:41.279722+00:00
-- url     : https://prove2.me/submissions/64578f93-3b07-493f-b27b-97a4bfee5cfe

import Mathlib
import Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryBorelEqDiagonalMulUnipotent
import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_97.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryBorelEqDiagonalMulUnipotentStatement
import Theorems.hex_89.hex_47.Thm_GlobalTheory_UnitaryBorel_borel_eq_diag_mul_unip_sameDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L) (n : ℕ)
    (β : GU σ n), IsBorelU β →
    ∃ t ν : GU σ n, β = t * ν ∧ IsUnipU ν ∧
      (∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) ∧
      ∀ i, ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i = ((β : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i := by
  first | exact @GlobalTheory.UnitaryBorel.borel_eq_diag_mul_unip_sameDiag | exact GlobalTheory.UnitaryBorel.borel_eq_diag_mul_unip_sameDiag | (intros; apply GlobalTheory.UnitaryBorel.borel_eq_diag_mul_unip_sameDiag <;> assumption)
