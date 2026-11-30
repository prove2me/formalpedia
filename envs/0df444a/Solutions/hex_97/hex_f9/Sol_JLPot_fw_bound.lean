-- Prove2me | solution 1 for JLPot.fw_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:58.138206+00:00
-- url     : https://prove2.me/submissions/ec076bb7-fb8c-469a-b8e0-722a118d8165

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Theorems.hex_c0.hex_b0.Thm_JLPot_reg_basic
import Theorems.hex_5e.hex_5c.Thm_JLPot_reg_convex
import Theorems.hex_ff.hex_59.Thm_JLPot_bottom_welfare
import Theorems.hex_a3.hex_2f.Thm_JLPot_abstract_bound

open MeasureTheory

namespace FWAux

lemma measurable_maxVal {n : ℕ} : Measurable (fun x : Fin (n + 1) → ℝ × ℝ => JLPot.maxVal x) := by
  unfold JLPot.maxVal
  have := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (n + 1))))
    Finset.univ_nonempty (f := fun j (x : Fin (n + 1) → ℝ × ℝ) => (x j).1)
    (fun j _ => (measurable_pi_apply j).fst)
  convert this using 1
  funext x
  rw [Finset.sup'_apply]

lemma measurable_maxBid {n : ℕ} : Measurable (fun x : Fin (n + 1) → ℝ × ℝ => JLPot.maxBid x) := by
  unfold JLPot.maxBid
  have := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (n + 1))))
    Finset.univ_nonempty (f := fun j (x : Fin (n + 1) → ℝ × ℝ) => (x j).2)
    (fun j _ => (measurable_pi_apply j).snd)
  convert this using 1
  funext x
  rw [Finset.sup'_apply]

end FWAux

theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (h : JLPot.FPEq μ sel V) :
    (1 - Real.exp (-2)) * ∫ x, JLPot.maxVal x ∂(Measure.pi μ) ≤
      ∫ x, JLPot.welfare sel x ∂(Measure.pi μ) := by
  have : ∀ j, IsProbabilityMeasure (μ j) := h.prob
  obtain ⟨hpos, hna, hmono, hwin⟩ := JLPot.reg_basic μ sel V h
  obtain ⟨hlip, hhold⟩ := JLPot.reg_convex μ sel V h hpos hna
  have R : JLPot.Reg μ (JLPot.lowBid μ) V :=
    { prob := h.prob
      g_nonneg := le_max_left _ _
      top_pos := hpos
      val := fun j => (h.good j).mono (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩)
      noatom := hna
      lip := hlip
      mono := hmono
      hold := hhold
      win := hwin }
  have hA := JLPot.abstract_bound μ (JLPot.lowBid μ) V R
  have hB := JLPot.bottom_welfare μ sel V h
  set g := JLPot.lowBid μ
  -- a.e. bound on the maximal value
  have hae : ∀ᵐ x ∂(Measure.pi μ), ∀ j, 0 ≤ (x j).1 ∧ (x j).1 ≤ V := by
    rw [ae_all_iff]
    intro j
    have hg : ∀ᵐ p ∂(μ j), 0 ≤ p.1 ∧ p.1 ≤ V := (h.good j).mono (fun p hp => ⟨hp.1, hp.2.1⟩)
    exact (Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually hg
  have hbd : ∀ᵐ x ∂(Measure.pi μ), ‖JLPot.maxVal x‖ ≤ V := by
    filter_upwards [hae] with x hx
    have h0 : 0 ≤ JLPot.maxVal x :=
      le_trans (hx 0).1 (Finset.le_sup' (fun j => (x j).1) (Finset.mem_univ 0))
    have h1 : JLPot.maxVal x ≤ V := Finset.sup'_le _ _ (fun j _ => (hx j).2)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hint : Integrable (fun x => JLPot.maxVal x) (Measure.pi μ) :=
    Integrable.of_bound FWAux.measurable_maxVal.aestronglyMeasurable V hbd
  have hi1 : Integrable (fun x => if g < JLPot.maxBid x then JLPot.maxVal x else 0)
      (Measure.pi μ) := by
    refine hint.mono ((Measurable.ite (measurableSet_lt measurable_const
      FWAux.measurable_maxBid) FWAux.measurable_maxVal measurable_const).aestronglyMeasurable) ?_
    filter_upwards with x
    split_ifs <;> simp
  have hi2 : Integrable (fun x => if JLPot.maxBid x ≤ g then JLPot.maxVal x else 0)
      (Measure.pi μ) := by
    refine hint.mono ((Measurable.ite (measurableSet_le FWAux.measurable_maxBid
      measurable_const) FWAux.measurable_maxVal measurable_const).aestronglyMeasurable) ?_
    filter_upwards with x
    split_ifs <;> simp
  have hsplit : ∫ x, JLPot.maxVal x ∂(Measure.pi μ) =
      (∫ x, (if g < JLPot.maxBid x then JLPot.maxVal x else 0) ∂(Measure.pi μ)) +
      ∫ x, (if JLPot.maxBid x ≤ g then JLPot.maxVal x else 0) ∂(Measure.pi μ) := by
    rw [← integral_add hi1 hi2]
    congr 1
    funext x
    by_cases hx : g < JLPot.maxBid x
    · simp [hx, not_le.mpr hx]
    · simp [hx, le_of_not_gt hx]
  rw [sub_mul, one_mul]
  linarith
