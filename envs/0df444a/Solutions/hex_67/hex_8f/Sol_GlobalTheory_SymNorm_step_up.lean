-- Prove2me | solution 1 for GlobalTheory.SymNorm.step_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:36:35.989299+00:00
-- url     : https://prove2.me/submissions/be2706c4-a42f-4531-a2e9-d606b7c729b1

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}
variable {ρ κ : ℕ} {X Y : Matrix (Fin n) (Fin n) k}
namespace GlobalTheory.SymNorm
theorem _root_.solution (hYX : Y * X = 1)
    (hP : ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j → X i p * Y q j = 0)
    {i p q : Fin n} (hip : X i p ≠ 0) (hpq : Prec ρ κ p q) : ∃ j : Fin n, Prec ρ κ i j ∧ X j q ≠ 0 := by
  by_contra hc
  push_neg at hc
  have h0 : (Y * X) q q = 0 := by
    rw [mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Prec ρ κ i j
    · rw [hc j hj, mul_zero]
    · rw [(mul_eq_zero.1 (hP p q hpq i j hj)).resolve_left hip, zero_mul]
  rw [hYX, one_apply_eq] at h0
  exact one_ne_zero h0
end GlobalTheory.SymNorm
