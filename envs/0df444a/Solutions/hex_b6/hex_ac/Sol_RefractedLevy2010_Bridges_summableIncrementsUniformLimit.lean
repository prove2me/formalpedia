-- Prove2me | solution 1 for RefractedLevy2010.Bridges.summableIncrementsUniformLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:00:13.028408+00:00
-- url     : https://prove2.me/submissions/e101fda4-4370-4b93-bc20-e6ae46b8699a

import Mathlib

open Set Filter Finset
open scoped Topology
noncomputable section

theorem solution {A : Type*} {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    (F : ℕ → A → E) (S : A → ℕ) (d : ℕ → ℝ) (hd : Summable d)
    (hF : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ x, S x ≤ k → dist (F n x) (F (n+1) x) ≤ d n) :
    ∃ f : A → E, (∀ x,Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ∀ k : ℕ,TendstoUniformlyOn F f atTop {x | S x ≤ k} := by
  let G (n : ℕ) := ∑ i ∈ range n,d i
  have hG : CauchySeq G := hd.hasSum.tendsto_sum_nat.cauchySeq
  have hU (k : ℕ) : UniformCauchySeqOn F atTop {x | S x ≤ k} := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro e he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hF k)
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hG e he
    have hD (m n : ℕ) (hm : max N M ≤ m) (hmn : m ≤ n) (x : A) (hx : S x ≤ k) :
        dist (F m x) (F n x) < e := by
      have hB := dist_le_Ico_sum_of_dist_le (f := fun n => F n x) (d := d) hmn
        (fun {u} hu _ => hN u ((le_max_left _ _).trans (hm.trans hu)) x hx)
      have hEq : ∑ i ∈ Ico m n,d i = G n-G m := sum_Ico_eq_sub _ hmn
      rw [hEq] at hB
      have hε := hM n ((le_max_right _ _).trans (hm.trans hmn)) m ((le_max_right _ _).trans hm)
      rw [Real.dist_eq] at hε
      exact (hB.trans (le_abs_self _)).trans_lt hε
    refine ⟨max N M,?_⟩
    intro m hm n hn x hx
    rcases le_total m n with H | H
    · exact hD m n hm H x hx
    · rw [dist_comm]
      exact hD n m hn H x hx
  have hP (x : A) : CauchySeq (fun n => F n x) :=
    (hU (S x)).cauchySeq (mem_setOf.mpr le_rfl)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hP x)
  exact ⟨f,hf,fun k => (hU k).tendstoUniformlyOn_of_tendsto (fun x _ => hf x)⟩
