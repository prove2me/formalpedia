-- Prove2me | solution 1 for Kyprianou.Ch05.discountSupOneIffInfZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:18:59.319847+00:00
-- url     : https://prove2.me/submissions/faa9fc92-bfd1-4617-a641-457caed6eac5

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
open Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The supremum of exponential discounts is one exactly when the
infimum of the extended nonnegative clocks is zero. -/
theorem solution (T : ℕ → ℝ≥0∞) :
    (⨆ n, if T n = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(T n).toReal))) = 1 ↔
      (⨅ n, T n) = 0 := by
  let D : ℝ≥0∞ → ℝ≥0∞ := fun t =>
    if t = ⊤ then 0 else ENNReal.ofReal (Real.exp (-t.toReal))
  have hm : Antitone D := by
    intro a b hab
    by_cases hb : b = ⊤
    · simp [D, hb]
    have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    simp only [D, if_neg ha, if_neg hb]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (ENNReal.toReal_mono hb hab)))
  have h0 : D 0 = 1 := by simp [D]
  have h1 (t : ℝ≥0∞) : D t ≤ 1 := by rw [← h0]; exact hm zero_le
  change (⨆ n, D (T n)) = 1 ↔ (⨅ n, T n) = 0
  constructor
  · intro h
    by_contra hn
    let c : ℝ≥0∞ := ⨅ n, T n
    have hc : 0 < c := bot_lt_iff_ne_bot.mpr hn
    have hlt : D c < 1 := by
      by_cases hc' : c = ⊤
      · simp [D, hc']
      rw [show D c = ENNReal.ofReal (Real.exp (-c.toReal)) by simp [D, hc']]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ENNReal.toReal_pos hn hc')))
    have hb : (⨆ n, D (T n)) ≤ D c := iSup_le fun n => hm (iInf_le T n)
    rw [h] at hb
    exact (not_lt_of_ge hb) hlt
  · intro h
    apply le_antisymm (iSup_le fun n => h1 (T n))
    by_contra hn
    have hlt : (⨆ n, D (T n)) < 1 := lt_of_not_ge hn
    let f : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(t : ℝ)))
    have hf : Continuous f := ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_subtype_val.neg)
    have hl : Tendsto (fun n : ℕ => f (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 1) := by
      have ht := hf.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [f, Function.comp_def] using ht
    obtain ⟨k, hk⟩ := ((tendsto_order.1 hl).1 _ hlt).exists
    have hk0 : (0 : ℝ≥0∞) < (1 / ((k : ℝ≥0) + 1) : ℝ≥0) := by exact_mod_cast (show (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 1) by positivity)
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp (h ▸ hk0)
    have hle := (hm hn.le).trans (le_iSup (fun n => D (T n)) n)
    let r : ℝ≥0 := 1 / ((k : ℝ≥0) + 1)
    have he : D (r : ℝ≥0∞) = f r := by
      simp only [D, f, ENNReal.coe_ne_top, if_false, ENNReal.coe_toReal]
    exact (not_lt_of_ge hle) (he.symm ▸ hk)
