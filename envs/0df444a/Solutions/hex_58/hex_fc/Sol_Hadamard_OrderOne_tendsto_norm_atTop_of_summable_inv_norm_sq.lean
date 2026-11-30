-- Prove2me | solution 1 for Hadamard.OrderOne.tendsto_norm_atTop_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:07:44.286673+00:00
-- url     : https://prove2.me/submissions/03885522-4d84-4775-8a08-9f4e0b2a72e1

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Theorems.hex_de.hex_f6.Thm_Hadamard_OrderOne_finite_norm_le_of_summable_inv_norm_sq

set_option autoImplicit false
open Filter
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ 2)) :
    Tendsto (fun i : ι => ‖z i‖) cofinite atTop := by
  refine tendsto_atTop.mpr ?_
  intro R
  by_cases hR : 0 < R
  · have hfin_le : ({i : ι | ‖z i‖ ≤ R} : Set ι).Finite :=
      finite_norm_le_of_summable_inv_norm_sq (z := z) hz0 h (R := R) hR
    have hfin_lt : ({i : ι | ‖z i‖ < R} : Set ι).Finite := by
      refine hfin_le.subset ?_
      intro i hi
      exact le_of_lt (by simpa [Set.mem_ofPred_eq] using hi)
    have : ({i : ι | ¬R ≤ ‖z i‖} : Set ι).Finite := by
      simpa [not_le] using hfin_lt
    exact (Filter.eventually_cofinite.2 this)
  · -- If `R ≤ 0`, this is trivial since norms are nonnegative.
    have hR' : R ≤ 0 := le_of_not_gt hR
    refine Filter.Eventually.of_forall ?_
    intro i
    have : (0 : ℝ) ≤ ‖z i‖ := norm_nonneg _
    linarith
end Hadamard.OrderOne
