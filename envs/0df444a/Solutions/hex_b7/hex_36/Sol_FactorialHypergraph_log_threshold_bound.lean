-- Prove2me | solution 1 for FactorialHypergraph.log_threshold_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:23.686475+00:00
-- url     : https://prove2.me/submissions/98f96927-68c7-4677-87c1-0a4aed7a57b7

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Theorems.hex_e4.hex_f2.Thm_FactorialHypergraph_log_le_two_sqrt

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {a t : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ht : (1840 / a) ^ 2 ≤ t) :
    Real.log 2 + Real.log 21 + Real.log t ≤ a / 80 * t := by
  have h1840 : 0 < 1840 / a := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set s := Real.sqrt t with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
  have hss : s ^ 2 = t := Real.sq_sqrt ht0.le
  have hsge : 1840 / a ≤ s := by
    have h := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_sq h1840.le] at h
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  have hlog21 : Real.log 21 ≤ 20 := by
    have := Real.log_le_sub_one_of_pos (x := (21 : ℝ)) (by norm_num)
    linarith
  have hlogt : Real.log t ≤ 2 * s := log_le_two_sqrt ht0
  have hbig : (1840 : ℝ) ≤ 1840 / a := by
    rw [le_div_iff₀ ha]; nlinarith
  have hs1 : (1840 : ℝ) ≤ s := le_trans hbig hsge
  have has : 1840 ≤ a * s := by
    rw [div_le_iff₀ ha] at hsge; linarith
  have hkey : 23 * s ≤ a / 80 * t := by
    rw [← hss]; nlinarith
  linarith
end FactorialHypergraph
