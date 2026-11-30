-- Prove2me | solution 1 for Hadamard.OrderOne.finite_norm_le_of_summable_inv_norm_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:07:11.567528+00:00
-- url     : https://prove2.me/submissions/04868acf-292d-46e2-83e1-bee82b1b6c77

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl

set_option autoImplicit false
open Filter
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ (p + 1)))
    {R : ℝ} (hR : 0 < R) :
    ({i : ι | ‖z i‖ ≤ R} : Set ι).Finite := by
  have ht : Tendsto (fun i : ι => (1 : ℝ) / ‖z i‖ ^ (p + 1)) cofinite (nhds 0) :=
    h.tendsto_cofinite_zero
  have hpos : (0 : ℝ) < (1 / R ^ (p + 1) : ℝ) := by positivity
  have hsmall : ∀ᶠ i in cofinite, (1 : ℝ) / ‖z i‖ ^ (p + 1) < 1 / R ^ (p + 1) :=
    ht.eventually (Iio_mem_nhds hpos)
  have hfinite_compl :
      ({i : ι | ¬((1 : ℝ) / ‖z i‖ ^ (p + 1) < 1 / R ^ (p + 1))} : Set ι).Finite := by
    have : ({i : ι | (1 : ℝ) / ‖z i‖ ^ (p + 1) < 1 / R ^ (p + 1)} : Set ι) ∈
        (cofinite : Filter ι) := hsmall
    have : ({i : ι | (1 : ℝ) / ‖z i‖ ^ (p + 1) < 1 / R ^ (p + 1)} : Set ι)ᶜ.Finite :=
      (Filter.mem_cofinite.1 this)
    simpa [Set.compl_ofPred] using this
  refine hfinite_compl.subset ?_
  intro i hi
  have hzpos : 0 < (‖z i‖ : ℝ) := norm_pos_iff.2 (hz0 i)
  have hzpos_pow : 0 < (‖z i‖ : ℝ) ^ (p + 1) := by positivity
  have hpow_le : (‖z i‖ : ℝ) ^ (p + 1) ≤ R ^ (p + 1) := by
    exact pow_le_pow_left₀ (norm_nonneg _) hi (p + 1)
  have hcontra : (1 : ℝ) / R ^ (p + 1) ≤ (1 : ℝ) / ‖z i‖ ^ (p + 1) :=
    one_div_le_one_div_of_le hzpos_pow hpow_le
  intro hlt
  exact (lt_irrefl (1 / R ^ (p + 1))) (lt_of_le_of_lt hcontra hlt)
end Hadamard.OrderOne
