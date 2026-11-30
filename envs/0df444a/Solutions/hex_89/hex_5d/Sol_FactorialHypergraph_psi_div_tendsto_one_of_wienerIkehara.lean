-- Prove2me | solution 1 for FactorialHypergraph.psi_div_tendsto_one_of_wienerIkehara
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:47:20.533793+00:00
-- url     : https://prove2.me/submissions/ddf313c4-bf6f-4ae9-b4d4-3686116d737a

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_b3.hex_b5.Thm_FactorialHypergraph_vonMangoldt_sum_div_tendsto_one_of_wienerIkehara

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution (hWI : WienerIkeharaTheorem) :
    Tendsto (fun x : ℝ => ψ x / x) atTop (nhds 1) := by
  have h1 := vonMangoldt_sum_div_tendsto_one_of_wienerIkehara hWI
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => ArithmeticFunction.vonMangoldt ⌊x⌋₊ / x) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hlog
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hx.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
      have hfl' : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl
      have h3 : ArithmeticFunction.vonMangoldt ⌊x⌋₊ ≤ Real.log x :=
        le_trans ArithmeticFunction.vonMangoldt_le_log
          (Real.log_le_log (by linarith) (Nat.floor_le hx0.le))
      gcongr
  have h4 := h1.add h2
  rw [add_zero] at h4
  refine h4.congr fun x => ?_
  rw [Chebyshev.psi_eq_sum_Icc, ← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ, add_div]
end FactorialHypergraph
