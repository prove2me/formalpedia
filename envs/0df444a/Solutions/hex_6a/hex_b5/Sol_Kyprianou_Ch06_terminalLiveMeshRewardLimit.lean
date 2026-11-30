-- Prove2me | solution 1 for Kyprianou.Ch06.terminalLiveMeshRewardLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:20:24.001731+00:00
-- url     : https://prove2.me/submissions/b6ab2681-c136-4a1a-adf5-bcab1dc14454

import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Classical
open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- The reward in the last live cell converges to the infimum of the live rewards. -/
theorem solution (S : Set NNReal) (W : NNReal → ℝ)
    (h0 : 0 ∈ S) (hd : ∀ a b : NNReal, a ≤ b → b ∈ S → a ∈ S)
    (hbound : ∃ B : NNReal, ∀ s ∈ S, s ≤ B)
    (hnext : ∀ s ∈ S, ∃ r ∈ S, s < r)
    (hW : AntitoneOn W S) (hpos : ∀ s ∈ S, 0 ≤ W s) :
    Tendsto (fun h : ℝ => ∑' n : ℕ,
      if h.toNNReal*(n:NNReal) ∈ S ∧ h.toNNReal*((n+1:ℕ):NNReal) ∉ S
      then W (h.toNNReal*(n:NNReal)) else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds (sInf (W '' S))) := by
  classical
  have hcell (h : ℝ) (hh : 0 < h) :
      ∃ n : ℕ, h.toNNReal*(n:NNReal) ∈ S ∧
        h.toNNReal*((n+1:ℕ):NNReal) ∉ S := by
    obtain ⟨B,hB⟩ := hbound
    obtain ⟨k,hk⟩ := exists_nat_gt ((B:ℝ)/h)
    have hk' : h.toNNReal*(k:NNReal) ∉ S := by
      intro hm
      have hh' := hB _ hm
      have hc : h*(k:ℝ) ≤ (B:ℝ) := by
        simpa [NNReal.coe_mul, Real.coe_toNNReal _ hh.le] using (NNReal.coe_le_coe.mpr hh')
      rw [div_lt_iff₀ hh] at hk
      nlinarith
    have he : ∃ n : ℕ, h.toNNReal*((n+1:ℕ):NNReal) ∉ S := by
      refine ⟨k,?_⟩
      intro hm
      apply hk'
      apply hd _ _ _ hm
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) (show 0 ≤ h.toNNReal from zero_le)
    refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
    by_cases hz : Nat.find he = 0
    · rw [hz]; simpa using h0
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [hj]
      exact not_not.mp (Nat.find_min he (by omega : j < Nat.find he))
  have hsum (h : ℝ) (n : ℕ)
      (hn : h.toNNReal*(n:NNReal) ∈ S)
      (hn' : h.toNNReal*((n+1:ℕ):NNReal) ∉ S) :
      (∑' k : ℕ, if h.toNNReal*(k:NNReal) ∈ S ∧
        h.toNNReal*((k+1:ℕ):NNReal) ∉ S
        then W (h.toNNReal*(k:NNReal)) else 0) = W (h.toNNReal*(n:NNReal)) := by
    rw [tsum_eq_single n]
    · rw [if_pos ⟨hn,hn'⟩]
    · intro k hk
      apply if_neg
      rintro ⟨hks,hks'⟩
      rcases lt_or_gt_of_ne hk with hkn|hnk
      · apply hks'
        apply hd _ _ _ hn
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show k+1 ≤ n by omega)) (show 0 ≤ h.toNNReal from zero_le)
      · apply hn'
        apply hd _ _ _ hks
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n+1 ≤ k by omega)) (show 0 ≤ h.toNNReal from zero_le)
  have hB : BddBelow (W '' S) := ⟨0,by rintro y ⟨s,hs,rfl⟩; exact hpos s hs⟩
  have hne : (W '' S).Nonempty := ⟨W 0,0,h0,rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with h hh
    obtain ⟨n,hn,hn'⟩ := hcell h hh
    rw [hsum h n hn hn']
    exact ha.trans_le (csInf_le hB ⟨_,hn,rfl⟩)
  · intro a ha
    obtain ⟨y,⟨s,hs,rfl⟩,hsa⟩ := (csInf_lt_iff hB hne).mp ha
    obtain ⟨r,hr,hsr⟩ := hnext s hs
    have hdelt : 0 < (r:ℝ)-(s:ℝ) := sub_pos.mpr (by exact_mod_cast hsr)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds hdelt)] with h hh hsmall
    obtain ⟨n,hn,hn'⟩ := hcell h hh
    rw [hsum h n hn hn']
    have hrlt : r < h.toNNReal*((n+1:ℕ):NNReal) := by
      by_contra! he
      exact hn' (hd _ _ he hr)
    have hrlt' : (r:ℝ) < h*((n:ℝ)+1) := by
      simpa [NNReal.coe_mul, Real.coe_toNNReal _ (le_of_lt hh),Nat.cast_add] using
        (NNReal.coe_lt_coe.mpr hrlt)
    have hsn : s ≤ h.toNNReal*(n:NNReal) := by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_mul,Real.coe_toNNReal _ (le_of_lt hh)]
      push_cast
      nlinarith
    exact (hW hs hn hsn).trans_lt hsa
