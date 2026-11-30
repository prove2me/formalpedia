-- Prove2me | solution 1 for FactorialHypergraph.primeCountingUpper_of_pnt_primeCounting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:08.09615+00:00
-- url     : https://prove2.me/submissions/4fdd0320-1dda-488c-841a-78a37a505be0

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_79.hex_f1.Thm_FactorialHypergraph_card_primesLE_eq_primeCounting

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution
    (h : Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ) * Real.log x / x) atTop (nhds 1)) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y := by
  have hlt : ∀ᶠ x : ℝ in atTop, (⌊x⌋₊.primeCounting : ℝ) * Real.log x / x < 1.02 :=
    h.eventually_lt_const (by norm_num)
  obtain ⟨X, hX⟩ :=
    ((eventually_gt_atTop (2 : ℝ)).and hlt).exists_forall_of_atTop
  refine ⟨⌈X⌉₊, fun y hy => ?_⟩
  have hXy : X ≤ (y : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast hy)
  obtain ⟨hy2, hylt⟩ := hX (y : ℝ) hXy
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < (y : ℝ))] at hylt
  rw [card_primesLE_eq_primeCounting, le_div_iff₀ hlog]
  rw [Nat.floor_natCast] at hylt
  linarith
end FactorialHypergraph
