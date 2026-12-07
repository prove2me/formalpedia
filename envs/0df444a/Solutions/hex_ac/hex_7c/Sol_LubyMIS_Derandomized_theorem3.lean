-- Prove2me | solution 1 for LubyMIS.Derandomized.theorem3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:19:47.819869+00:00
-- url     : https://prove2.me/submissions/704b4eed-e581-4ace-8d3b-a04b15824665

import Mathlib
import Definitions.hex_a4.hex_63.Def_LubyMIS_Derandomized_Basic
import Theorems.hex_b7.hex_18.Thm_LubyMIS_Derandomized_lemmaD
import Theorems.hex_16.hex_2e.Thm_LubyMIS_Derandomized_eliminated_ge_half_degree_sum
import Theorems.hex_48.hex_f1.Thm_LubyMIS_Derandomized_degree_sum_ge_edges

set_option autoImplicit false

namespace LubyMIS.Derandomized.GlueLib
open MeasureTheory ProbabilityTheory

lemma meas_selectB {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {Ω : Type*} [MeasurableSpace Ω]
    (coin : V → Ω → Bool) (hmeas : ∀ v, Measurable (coin v)) (i : V) :
    MeasurableSet {ω | i ∈ selectB H (fun v => coin v ω)} := by
  have e : {ω | i ∈ selectB H (fun v => coin v ω)} =
      {ω | coin i ω = true} ∩ ⋂ j : V, {ω | H.Adj i j → coin j ω = true → H.degree j < H.degree i} := by
    ext ω; simp [selectB]
  rw [e]
  refine (hmeas i (measurableSet_singleton true)).inter (MeasurableSet.iInter fun j => ?_)
  by_cases h1 : H.Adj i j
  · by_cases h2 : H.degree j < H.degree i
    · have : {ω | H.Adj i j → coin j ω = true → H.degree j < H.degree i} = Set.univ := by
        ext ω; simp [h2]
      rw [this]; exact MeasurableSet.univ
    · have : {ω | H.Adj i j → coin j ω = true → H.degree j < H.degree i} = {ω | coin j ω = true}ᶜ := by
        ext ω; simp [h1, h2]
      rw [this]; exact (hmeas j (measurableSet_singleton true)).compl
  · have : {ω | H.Adj i j → coin j ω = true → H.degree j < H.degree i} = Set.univ := by
      ext ω; simp [h1]
    rw [this]; exact MeasurableSet.univ

theorem glue {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (coin : V → Ω → Bool) (hmeas : ∀ v, Measurable (coin v))
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hC : ∀ i, μ.real {ω | i ∈ nbhd H (selectB H (fun v => coin v ω))} ≥ κ * min (sumInv H i) 1) :
    (∫ ω, (eliminated H (selectB H (fun v => coin v ω)) : ℝ) ∂μ) ≥
      κ / 2 * (H.edgeFinset.card : ℝ) := by
  classical
  obtain ⟨h1, h2⟩ := eliminated_ge_half_degree_sum H μ (fun ω => selectB H (fun v => coin v ω))
    (meas_selectB H coin hmeas)
  have hE := degree_sum_ge_edges H
  have hmin : ∑ i, (H.degree i : ℝ) * min (sumInv H i) 1 ≥
      (∑ i ∈ Finset.univ.filter (fun i => sumInv H i ≤ 2), (H.degree i : ℝ) * sumInv H i / 2) +
        (∑ i ∈ Finset.univ.filter (fun i => 2 < sumInv H i), (H.degree i : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => sumInv H i ≤ 2)]
    apply add_le_add
    · apply Finset.sum_le_sum; intro i hi
      simp only [Finset.mem_filter] at hi
      have hd : (0 : ℝ) ≤ H.degree i := Nat.cast_nonneg _
      have hs : 0 ≤ sumInv H i := by
        unfold sumInv; apply Finset.sum_nonneg; intro j _; positivity
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hd
      rcases le_total (sumInv H i) 1 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [hi.2]
    · apply le_of_eq
      apply Finset.sum_congr (by ext i; simp) ; intro i hi
      simp only [Finset.mem_filter, not_le] at hi
      rw [min_eq_right (by linarith [hi.2]), mul_one]
  have hsum : ∑ i, (H.degree i : ℝ) * μ.real {ω | i ∈ nbhd H (selectB H (fun v => coin v ω))} ≥
      κ * ∑ i, (H.degree i : ℝ) * min (sumInv H i) 1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have := hC i
    have hd : (0 : ℝ) ≤ H.degree i := Nat.cast_nonneg _
    nlinarith
  have : κ * ∑ i, (H.degree i : ℝ) * min (sumInv H i) 1 ≥ κ * (H.edgeFinset.card : ℝ) :=
    mul_le_mul_of_nonneg_left (le_trans hE hmin) hκ
  linarith

end LubyMIS.Derandomized.GlueLib

open MeasureTheory ProbabilityTheory LubyMIS.Derandomized in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (n q : ℕ) (hq : q.Prime) (hnq : n ≤ q)
    (hq2 : q ≤ 2 * n) (hV : Fintype.card V ≤ n) (hdeg : ∀ i, 16 * H.degree i < n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (coin : V → Ω → Bool) (hmeas : ∀ v, Measurable (coin v))
    (hpair : Pairwise fun u v => IndepFun (coin u) (coin v) μ)
    (hmarg : ∀ v, 1 ≤ H.degree v →
      μ.real {ω | coin v ω = true} = ((q / (2 * H.degree v) : ℕ) : ℝ) / q) :
    (∫ ω, (eliminated H (selectB H (fun v => coin v ω)) : ℝ) ∂μ) ≥
      1 / 18 * (H.edgeFinset.card : ℝ) := by
  have := LubyMIS.Derandomized.GlueLib.glue H μ coin hmeas (1 / 9) (by norm_num)
    (fun i => lemmaD H n q hq hnq hq2 hV hdeg μ coin hmeas hpair hmarg i)
  norm_num at this ⊢
  linarith
