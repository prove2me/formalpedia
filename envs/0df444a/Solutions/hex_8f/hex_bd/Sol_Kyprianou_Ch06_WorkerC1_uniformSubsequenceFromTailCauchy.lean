-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.uniformSubsequenceFromTailCauchy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:24:46.24429+00:00
-- url     : https://prove2.me/submissions/41368bf1-94a3-42a7-9c58-4caf9966a312

import Mathlib
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega I : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Z : Nat → I → Omega → Real)
    (hTail : ∀ e p : Real, 0 < e → 0 < p → ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m →
      P {w | ∃ t : I, e < dist (Z n t w) (Z m t w)} ≤ ENNReal.ofReal p) :
    ∃ (k : Nat → Nat) (L : I → Omega → Real), StrictMono k ∧
      ∀ᵐ w ∂P, ∀ e : Real, 0 < e → ∃ N : Nat, ∀ n ≥ N, ∀ t : I,
        dist (Z (k n) t w) (L t w) < e := by
  classical
  let a (n : Nat) : NNReal := (1/2)^n
  have ha (n : Nat) : 0 < (a n : Real) := by
    change 0 < (((1/2 : NNReal)^n : NNReal) : Real)
    positivity
  choose B hB using fun n : Nat => hTail (a n) (a n) (ha n) (ha n)
  let k : Nat → Nat := Nat.rec (B 0) (fun n prev => max (prev+1) (B (n+1)))
  have hkB (n : Nat) : B n ≤ k n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (k n)).trans_le (le_max_left _ _)
  let E (n : Nat) : Set Omega := {w | ∃ t : I, (a n : Real) < dist (Z (k n) t w) (Z (k (n+1)) t w)}
  have hE (n : Nat) : P (E n) ≤ (a n : ENNReal) := by
    simpa using hB n (k n) (k (n+1)) (hkB n) ((hkB n).trans (hk.monotone (Nat.le_succ n)))
  have hsa : Summable a := NNReal.summable_geometric (by norm_num : (1/2 : NNReal) < 1)
  have hsum : (∑' n, P (E n)) ≠ ∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum hE).trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mpr hsa)))
  let L (t : I) (w : Omega) : Real :=
    if h : ∃ x : Real, Tendsto (fun n => Z (k n) t w) atTop (nhds x) then Classical.choose h else 0
  refine ⟨k,L,hk,?_⟩
  filter_upwards [ae_eventually_notMem hsum] with w hw
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp hw
  have hstep (n : Nat) (hn : N0 ≤ n) (t : I) :
      dist (Z (k n) t w) (Z (k (n+1)) t w) ≤ (a n : Real) := by
    apply le_of_not_gt
    intro hh
    exact hN0 n hn ⟨t,hh⟩
  have hs : Summable (fun n => (a n : Real)) := by
    simpa [a] using summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : Real)) (by norm_num : (1/2 : Real) < 1)
  have htail : Tendsto (fun n : Nat => ∑' j : Nat, (a (j+n) : Real)) atTop (nhds 0) :=
    tendsto_sum_nat_add (fun n => (a n : Real))
  have hpair (e : Real) (he : 0 < e) : ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → ∀ t : I,
      dist (Z (k n) t w) (Z (k m) t w) < e := by
    have hev := htail.eventually (gt_mem_nhds he)
    obtain ⟨B,hB⟩ := eventually_atTop.mp hev
    refine ⟨max N0 B,?_⟩
    have hordered (n m : Nat) (hn : max N0 B ≤ n) (hnm : n ≤ m) (t : I) :
        dist (Z (k n) t w) (Z (k m) t w) < e := by
      have h := dist_le_Ico_sum_of_dist_le (f := fun n => Z (k n) t w) hnm
        (fun {i} hi _ => hstep i ((le_max_left _ _).trans (hn.trans hi)) t)
      rw [Finset.sum_Ico_eq_sum_range] at h
      have hs' : Summable (fun j : Nat => (a (n+j) : Real)) :=
        hs.comp_injective (add_right_injective n)
      have hsum' := hs'.sum_le_tsum (Finset.range (m-n)) (fun i _ => NNReal.zero_le_coe)
      have htail' : (∑' j : Nat, (a (n+j) : Real)) < e := by
        simpa [add_comm] using hB n ((le_max_right _ _).trans hn)
      exact (h.trans hsum').trans_lt htail'
    intro n m hn hm t
    rcases le_total n m with h | h
    · exact hordered n m hn h t
    · rw [dist_comm]
      exact hordered m n hm h t
  have hL (t : I) : Tendsto (fun n => Z (k n) t w) atTop (nhds (L t w)) := by
    have hC : CauchySeq (fun n => Z (k n) t w) := by
      apply Metric.cauchySeq_iff.mpr
      intro e he
      obtain ⟨N,hN⟩ := hpair e he
      exact ⟨N,fun n hn m hm => hN n m hn hm t⟩
    have hex : ∃ x : Real, Tendsto (fun n => Z (k n) t w) atTop (nhds x) :=
      cauchySeq_tendsto_of_complete hC
    simp only [L,dif_pos hex]
    exact Classical.choose_spec hex
  intro e he
  obtain ⟨N,hN⟩ := hpair (e/2) (by positivity)
  refine ⟨N,?_⟩
  intro n hn t
  have hle : dist (Z (k n) t w) (L t w) ≤ e/2 := by
    apply le_of_tendsto (tendsto_const_nhds.dist (hL t))
    exact eventually_atTop.mpr ⟨N,fun m hm => (hN n m hn hm t).le⟩
  linarith
