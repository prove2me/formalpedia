-- Prove2me | solution 1 for GlobalTheory.SymNorm.dp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:06:14.257849+00:00
-- url     : https://prove2.me/submissions/2fec6269-6efc-4ac6-9766-e2e6c014f933

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
import Theorems.hex_99.hex_4e.Thm_GlobalTheory_SymNorm_dp_lt
import Theorems.hex_37.hex_14.Thm_GlobalTheory_SymNorm_exists_succ
import Theorems.hex_67.hex_8f.Thm_GlobalTheory_SymNorm_step_up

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
theorem _root_.solution (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (hκ : 2 ≤ κ) (hYX : Y * X = 1)
    (hP : ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j → X i p * Y q j = 0) :
    ∀ d : ℕ, ∀ i a : Fin n, X i a ≠ 0 → d ≤ dp n ρ κ a → d ≤ dp n ρ κ i := by
  intro d
  induction d with
  | zero => intros; exact Nat.zero_le _
  | succ d ih =>
    intro i a hia hd
    obtain ⟨q, haq, hq⟩ := exists_succ hn hρ a (by omega)
    obtain ⟨j, hij, hjq⟩ := step_up hYX hP hia haq
    have h1 := ih j q hjq (by omega)
    have h2 := dp_lt hn (by omega) j.2 hij
    omega
end GlobalTheory.SymNorm
