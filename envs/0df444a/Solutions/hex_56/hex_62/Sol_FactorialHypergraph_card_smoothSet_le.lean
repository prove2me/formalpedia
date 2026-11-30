-- Prove2me | solution 1 for FactorialHypergraph.card_smoothSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:40:58.882225+00:00
-- url     : https://prove2.me/submissions/573e6ecf-31df-4b47-934f-5296828ed35f

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_95.hex_14.Thm_FactorialHypergraph_logProd_lower
import Theorems.hex_e4.hex_f2.Thm_FactorialHypergraph_log_le_two_sqrt


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {C₃ : ℝ} {N : ℕ} (hC₃ : 0 ≤ C₃) (hN : 2 ≤ N)
    (hlogbig : 50 * C₃ + 20000 ≤ Real.log N)
    (hupper : ∑ i ∈ smoothSet N, Real.log (fq i) ≤ (N : ℝ) * Real.log N + C₃ * N) :
    ((smoothSet N).card : ℝ) ≤ 0.52 * (N : ℝ) := by
  classical
  set t : ℝ := Real.log N with ht
  have ht0 : (20000 : ℝ) ≤ t := by linarith
  have htpos : (0 : ℝ) < t := by linarith
  set s : ℝ := Real.sqrt t with hs
  have hss : s * s = t := Real.mul_self_sqrt (le_of_lt htpos)
  have hs141 : (141 : ℝ) ≤ s := by
    have h1 : Real.sqrt 19881 ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt 19881 = 141 := by
      rw [show (19881 : ℝ) = 141 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [h1, h2 ▸ h1]
  have hlogt : Real.log t ≤ 2 * s := log_le_two_sqrt htpos
  have hkey : C₃ + 1.04 * Real.log t ≤ 0.04 * t := by nlinarith
  have hD : (0 : ℝ) < 2 * t - 2 * Real.log t := by nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have hlower := logProd_lower hN htpos
  have hstep : ((smoothSet N).card : ℝ) * (2 * t - 2 * Real.log t)
      ≤ 0.52 * (N : ℝ) * (2 * t - 2 * Real.log t) := by
    have h1 : ((smoothSet N).card : ℝ) * (2 * t - 2 * Real.log t)
        ≤ (N : ℝ) * t + C₃ * N := le_trans hlower hupper
    nlinarith
  exact le_of_mul_le_mul_right (by linarith [hstep]) hD
end FactorialHypergraph
