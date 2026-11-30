-- Prove2me | solution 1 for SumsDifferences.NonShannon.pushEntropy_copy_ci
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:19.271356+00:00
-- url     : https://prove2.me/submissions/42caf452-15d7-4b0a-927f-2fa3239b6363

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Theorems.hex_74.hex_b6.Thm_SumsDifferences_NonShannon_mem_copySet
public import Theorems.hex_80.hex_0d.Thm_SumsDifferences_NonShannon_copyW_nonneg
public import Theorems.hex_26.hex_61.Thm_SumsDifferences_NonShannon_pushWeight_pos_of_pos
public import Theorems.hex_23.hex_8f.Thm_SumsDifferences_NonShannon_copy_sum_fst
public import Theorems.hex_ea.hex_b3.Thm_SumsDifferences_NonShannon_copy_sum_snd
public import Theorems.hex_be.hex_ed.Thm_SumsDifferences_NonShannon_pushWeight_copy_ci
public import Theorems.hex_14.hex_3b.Thm_SumsDifferences_sum_negMulLog_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    [DecidableEq α] [DecidableEq β] (F : ι → α) (G : ι → β) :
    pushEntropy (copySet s K) (copyW s p K) (fun q => (F q.1, G q.2, K q.1)) + pushEntropy s p K
      = pushEntropy s p (fun i => (F i, K i)) + pushEntropy s p (fun i => (G i, K i)) := by
  classical
  set a := pushWeight s p (fun i => (F i, K i))
  set b := pushWeight s p (fun i => (G i, K i))
  set c := pushWeight s p K
  rw [← sum_negMulLog_pushWeight (copySet s K), ← sum_negMulLog_pushWeight s p K,
    ← sum_negMulLog_pushWeight s p (fun i => (F i, K i)),
    ← sum_negMulLog_pushWeight s p (fun i => (G i, K i))]
  have hterm : ∀ q ∈ copySet s K,
      -(copyW s p K q * Real.log (pushWeight (copySet s K) (copyW s p K)
          (fun q => (F q.1, G q.2, K q.1)) (F q.1, G q.2, K q.1)))
        = copyW s p K q * (-(Real.log (a (F q.1, K q.1))))
          + copyW s p K q * (-(Real.log (b (G q.2, K q.2))))
          - copyW s p K q * (-(Real.log (c (K q.1)))) := by
    intro q hq
    have hq' := mem_copySet.mp hq
    rw [pushWeight_copy_ci K F G]
    rcases (copyW_nonneg hp K hq).lt_or_eq with hw | hw
    · have hp1 : 0 < p q.1 := by
        rcases (hp _ hq'.1).lt_or_eq with h | h
        · exact h
        · exfalso; simp only [copyW, ← h, zero_mul, zero_div] at hw; exact lt_irrefl _ hw
      have hp2 : 0 < p q.2 := by
        rcases (hp _ hq'.2.1).lt_or_eq with h | h
        · exact h
        · exfalso; simp only [copyW, ← h, mul_zero, zero_div] at hw; exact lt_irrefl _ hw
      have ha : 0 < a (F q.1, K q.1) := pushWeight_pos_of_pos hp (fun i => (F i, K i)) hq'.1 hp1
      have hb : 0 < b (G q.2, K q.2) := pushWeight_pos_of_pos hp (fun i => (G i, K i)) hq'.2.1 hp2
      have hc : 0 < c (K q.1) := pushWeight_pos_of_pos hp K hq'.1 hp1
      rw [← hq'.2.2] at hb
      rw [Real.log_div (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne', hq'.2.2]
      ring
    · rw [← hw]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    copy_sum_fst hp K (fun i => -(Real.log (a (F i, K i)))),
    copy_sum_snd hp K (fun i => -(Real.log (b (G i, K i)))),
    copy_sum_fst hp K (fun i => -(Real.log (c (K i))))]
  have e : ∀ (w : ι → ℝ), ∑ i ∈ s, p i * -(Real.log (w i)) = ∑ i ∈ s, -(p i * Real.log (w i)) :=
    fun w => Finset.sum_congr rfl fun i _ => by ring
  rw [e, e, e]
  ring
end SumsDifferences.NonShannon
