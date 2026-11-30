-- Prove2me | solution 1 for Nikodym.LowerBound.EventuallyPoly.partialSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:42:45.736723+00:00
-- url     : https://prove2.me/submissions/1912b73c-66ee-4ab6-b751-79113452920d

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_29.hex_8a.Thm_Nikodym_LowerBound_EventuallyPoly_congr
import Theorems.hex_97.hex_ee.Thm_Nikodym_LowerBound_EventuallyPoly_add
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


section
namespace Nikodym.LowerBound
open Finset Polynomial Filter
namespace EventuallyPoly
private lemma exists_poly_sum_range (p : Polynomial ℚ) :
    ∃ q : Polynomial ℚ, ∀ t : ℕ, ∑ u ∈ range (t + 1), p.eval (u : ℚ) = q.eval (t : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun t ↦ by simp only [eval_add, sum_add_distrib, hP, hQ]⟩
  | monomial n c =>
    refine ⟨C c * (∑ i ∈ range (n + 1),
      C (_root_.bernoulli i * ((n + 1).choose i : ℚ) / (n + 1)) * X ^ (n + 1 - i)).comp (X + 1),
      fun t ↦ ?_⟩
    simp only [eval_monomial, ← mul_sum, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one,
      eval_finsetSum, eval_pow]
    congr 1
    have h := sum_range_pow (t + 1) n
    push_cast at h
    rw [h]
    exact sum_congr rfl fun i _ ↦ by ring
end EventuallyPoly
variable {N : ℕ}
variable {K : Type*} [Field K] {d : ℕ}
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly
namespace Nikodym.LowerBound.EventuallyPoly
theorem _root_.solution {h : ℕ → ℚ} (hh : EventuallyPoly h) :
    EventuallyPoly (fun t ↦ ∑ u ∈ range (t + 1), h u) := by
  obtain ⟨p, hp⟩ := hh
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  obtain ⟨q, hq⟩ := exists_poly_sum_range p
  refine ⟨q + C (∑ u ∈ range N, (h u - p.eval (u : ℚ))), ?_⟩
  filter_upwards [eventually_ge_atTop N] with t ht
  rw [eval_add, eval_C, ← hq]
  have hsum : ∑ u ∈ range N, (h u - p.eval (u : ℚ)) =
      ∑ u ∈ range (t + 1), (h u - p.eval (u : ℚ)) := by
    have hsub : range N ⊆ range (t + 1) := by
      intro u hu
      rw [mem_range] at hu ⊢
      omega
    apply sum_subset hsub
    intro u _ hu
    rw [mem_range, not_lt] at hu
    rw [hN u hu, sub_self]
  rw [hsum, sum_sub_distrib]
  ring
end Nikodym.LowerBound.EventuallyPoly
