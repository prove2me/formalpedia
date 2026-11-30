-- Prove2me | solution 1 for PositivityTheory.HtPt.Ra.val_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:42:50.489056+00:00
-- url     : https://prove2.me/submissions/efcb02d2-64bd-47e4-b8c1-b7e46f09cdfb

import Mathlib
import Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
import Theorems.hex_49.hex_17.Thm_PositivityTheory_HtPt_Ra_val_root
import Theorems.hex_b3.hex_91.Thm_PositivityTheory_HtPt_Ra_val_pow_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra
open Polynomial
variable {K : Type} [Field K] (v : Valuation K NNReal)
namespace PositivityTheory.HtPt.Ra
theorem _root_.solution (p : ℕ) [Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    v (ζ - 1) ^ (p - 1) = v (p : K) := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have h := congrArg v hζ.prod_one_sub_pow_eq_order
  rw [map_prod] at h
  push_cast
  rw [← h, Finset.prod_congr rfl (g := fun _ => v (ζ - 1))]
  · simp
  intro k hk
  have hk' := Finset.mem_range.1 hk
  have hc : Nat.Coprime (k + 1) (n + 1) :=
    (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have h2 := hζ.pow_of_coprime _ hc
  rw [v.map_sub_swap]
  refine le_antisymm (val_pow_sub_one v (val_root v _ hp.ne_zero hζ.pow_eq_one) _) ?_
  obtain ⟨i, -, hi⟩ := h2.eq_pow_of_pow_eq_one hζ.pow_eq_one
  conv_lhs => rw [← hi]
  exact val_pow_sub_one v (val_root v _ hp.ne_zero h2.pow_eq_one) _
end PositivityTheory.HtPt.Ra
