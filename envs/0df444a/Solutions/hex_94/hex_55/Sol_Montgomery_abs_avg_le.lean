-- Prove2me | solution 1 for Montgomery.abs_avg_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:36:57.491049+00:00
-- url     : https://prove2.me/submissions/81f56b0b-1833-4475-bfca-0690594bda53

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {ℋ : Finset (Finset V)} (ψA : Finset V → Finset V → ℝ) (K : Finset V)
    (b : Finset V → ℝ) (hb : ∀ A ∈ ℋ, |ψA A K| ≤ b A) :
    |((#ℋ : ℝ)⁻¹ • ∑ A ∈ ℋ, ψA A) K| ≤ (#ℋ : ℝ)⁻¹ * ∑ A ∈ ℋ, b A := by
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hb))
    (by positivity)
end Montgomery
