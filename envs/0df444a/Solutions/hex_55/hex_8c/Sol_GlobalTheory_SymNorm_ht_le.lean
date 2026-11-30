-- Prove2me | solution 1 for GlobalTheory.SymNorm.ht_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:10.252229+00:00
-- url     : https://prove2.me/submissions/0c845f77-8bd5-46c2-9408-94509bfbb2ea

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
import Theorems.hex_28.hex_16.Thm_GlobalTheory_SymNorm_ht_lt
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SymNorm_exists_pred
import Theorems.hex_a6.hex_f4.Thm_GlobalTheory_SymNorm_step_down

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
theorem _root_.solution (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (hκ : 2 ≤ κ) (hXY : X * Y = 1)
    (hP' : ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j → Y i p * X q j = 0) :
    ∀ d : ℕ, ∀ i a : Fin n, X i a ≠ 0 → d ≤ ht ρ κ i → d ≤ ht ρ κ a := by
  intro d
  induction d with
  | zero => intros; exact Nat.zero_le _
  | succ d ih =>
    intro i a hia hd
    obtain ⟨c, hci, hc⟩ := exists_pred hn hρ hκ i (by omega)
    obtain ⟨j, hja, hcj⟩ := step_down hXY hP' hia hci
    have h1 := ih c j hcj (by omega)
    have h2 := ht_lt (by omega) hja
    omega
end GlobalTheory.SymNorm
