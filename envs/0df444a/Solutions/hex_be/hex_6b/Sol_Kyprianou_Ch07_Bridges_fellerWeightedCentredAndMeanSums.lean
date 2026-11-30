-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.fellerWeightedCentredAndMeanSums
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:19:01.462149+00:00
-- url     : https://prove2.me/submissions/bcf538db-d115-46f0-a0be-fcf0a3c7cb35

import Theorems.hex_7b.hex_c7.Thm_DurrettProbability_kronecker_lemma
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Filter
open scoped BigOperators Topology
set_option autoImplicit false

theorem solution (a c d : Nat → Real) (ha : ∀ n,0 < a n)
    (hMono : Monotone a) (hr : Monotone (fun n => a n/((n:Real)+1)))
    (hat : Tendsto a atTop atTop) (hc : ∀ n,0 ≤ c n)
    (hcLim : Tendsto (fun n : Nat => ((n:Real)+1)*c n) atTop (nhds 0))
    (hd : ∃ L : Real,Tendsto (fun N => ∑ n ∈ Finset.range N,d n) atTop (nhds L)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n,a i*(d i+c i))/a n) atTop (nhds 0) := by
  have hd' : ∃ L : Real,Tendsto
      (fun N => ∑ i ∈ Finset.range N,(a i*d i)/a i) atTop (nhds L) := by
    obtain ⟨L,hL⟩ := hd
    refine ⟨L,?_⟩
    simpa only [mul_div_cancel_left₀ _ (ha _).ne'] using hL
  have hk := DurrettProbability.kronecker_lemma a (fun i => a i*d i)
    ha hMono hat hd'
  have hm : Tendsto (fun n => (∑ i ∈ Finset.range n,a i*c i)/a n) atTop (nhds 0) := by
    have hUpper := hcLim.cesaro
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    · exact Eventually.of_forall fun n => div_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (hc i)) (ha n).le
    · filter_upwards [eventually_ge_atTop (1:Nat)] with n hn
      have hnp : 0 < (n:Real) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
      have hB (i : Nat) (hi : i ∈ Finset.range n) :
          a i*c i/a n ≤ ((i:Real)+1)*c i/(n:Real) := by
        have hh := hr (Finset.mem_range.mp hi).le
        have hR : a i*((n:Real)+1) ≤ a n*((i:Real)+1) :=
          (div_le_div_iff₀ (by positivity) (by positivity)).1 hh
        apply (div_le_div_iff₀ (ha n) hnp).2
        calc
          a i*c i*(n:Real) = (a i*(n:Real))*c i := by ring
          _ ≤ (a i*((n:Real)+1))*c i :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (ha i).le) (hc i)
          _ ≤ (a n*((i:Real)+1))*c i := mul_le_mul_of_nonneg_right hR (hc i)
          _ = _ := by ring
      rw [Finset.sum_div,← div_eq_inv_mul,Finset.sum_div]
      exact Finset.sum_le_sum hB
  have h := hk.add hm
  simp only [zero_add] at h
  convert h using 1
  funext n
  simp_rw [mul_add,Finset.sum_add_distrib,add_div]
