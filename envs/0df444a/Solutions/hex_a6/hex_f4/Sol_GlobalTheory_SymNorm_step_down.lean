-- Prove2me | solution 1 for GlobalTheory.SymNorm.step_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:36:51.335799+00:00
-- url     : https://prove2.me/submissions/7464b684-f39d-4fa0-9524-549720a5fefd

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
theorem _root_.solution (hXY : X * Y = 1)
    (hP' : ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j → Y i p * X q j = 0)
    {i a c : Fin n} (hia : X i a ≠ 0) (hci : Prec ρ κ c i) : ∃ j : Fin n, Prec ρ κ j a ∧ X c j ≠ 0 := by
  by_contra hc
  push_neg at hc
  have h0 : (X * Y) c c = 0 := by
    rw [mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Prec ρ κ j a
    · rw [hc j hj, zero_mul]
    · rw [(mul_eq_zero.1 (hP' c i hci j a hj)).resolve_right hia, mul_zero]
  rw [hXY, one_apply_eq] at h0
  exact one_ne_zero h0
end GlobalTheory.SymNorm
