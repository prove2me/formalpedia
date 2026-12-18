-- Prove2me | solution 1 for RiskBasedADL.tail_exposure_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:23:45.75726+00:00
-- url     : https://prove2.me/submissions/680fb49b-a15c-4ee2-8677-97e9669b1fc1

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions

open MeasureTheory RiskBasedADL RiskBasedADL.SingleAssetModel

lemma RBADL_MISC_pos_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pτ : ℝ) (pT : Ω → ℝ)
    (h23 : Assumption23 P pτ pT) {c d : ℝ} (hc : pτ ≤ c) (hcd : c < d) :
    0 < P {ω | c < pT ω ∧ pT ω < d} := by
  obtain ⟨hmeas, _, f, hf, hlaw, hfpos⟩ := h23
  have h1 : P.map pT (Set.Ioo c d) ≠ 0 := by
    rw [hlaw]
    intro h0
    rw [withDensity_apply_eq_zero hf] at h0
    have : {x | f x ≠ 0} ∩ Set.Ioo c d = Set.Ioo c d :=
      Set.inter_eq_right.2 (fun p hp => (hfpos p (hc.trans hp.1.le)).ne')
    rw [this, Real.volume_Ioo] at h0
    simp at h0
    linarith
  rw [Measure.map_apply hmeas measurableSet_Ioo] at h1
  exact pos_iff_ne_zero.2 h1

theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) :
    StrictMonoOn (M.vFun P pT) (Set.Icc 0 M.maxLev0) := by
  have hp := M.pτ_pos
  have hYi : Integrable (fun ω => pT ω - M.pτ) P := h23.2.1.sub (integrable_const _)
  have hset : ∀ c, MeasurableSet {ω | c ≤ pT ω - M.pτ} :=
    fun c => measurableSet_le measurable_const (h23.1.sub_const _)
  have hg : ∀ c, Integrable (Set.indicator {ω | c ≤ pT ω - M.pτ} (fun ω => pT ω - M.pτ)) P :=
    fun c => hYi.indicator (hset c)
  intro a ha b hb hab
  have hb0 : 0 < b := lt_of_le_of_lt ha.1 hab
  have hpb : 0 < M.pτ / b := div_pos hp hb0
  unfold vFun
  rw [if_neg hb0.ne']
  by_cases ha0 : a = 0
  · rw [if_pos ha0]
    have hnn : 0 ≤ Set.indicator {ω | M.pτ / b ≤ pT ω - M.pτ} (fun ω => pT ω - M.pτ) := by
      intro ω
      simp only [Pi.zero_apply, Set.indicator_apply, Set.mem_setOf_eq]
      split_ifs with h
      · linarith
      · exact le_rfl
    rw [integral_pos_iff_support_of_nonneg hnn (hg _)]
    have := RBADL_MISC_pos_prob P M.pτ pT h23 (c := M.pτ + M.pτ / b)
      (d := M.pτ + M.pτ / b + 1) (by linarith) (by linarith)
    refine lt_of_lt_of_le this (measure_mono ?_)
    intro ω hω
    obtain ⟨h1, h2⟩ := hω
    simp only [Function.mem_support, Set.indicator_apply, Set.mem_setOf_eq]
    rw [if_pos (by linarith)]
    linarith
  · rw [if_neg ha0]
    have ha0' : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
    have hlt : M.pτ / b < M.pτ / a := div_lt_div_of_pos_left hp ha0' hab
    rw [← sub_pos, ← integral_sub (hg _) (hg _)]
    have hnn : 0 ≤ fun ω => Set.indicator {ω | M.pτ / b ≤ pT ω - M.pτ} (fun ω => pT ω - M.pτ) ω -
        Set.indicator {ω | M.pτ / a ≤ pT ω - M.pτ} (fun ω => pT ω - M.pτ) ω := by
      intro ω
      simp only [Pi.zero_apply, Set.indicator_apply, Set.mem_setOf_eq]
      split_ifs with h1 h2 h2
      · linarith
      · linarith
      · linarith
      · linarith
    rw [integral_pos_iff_support_of_nonneg hnn ((hg _).sub (hg _))]
    have := RBADL_MISC_pos_prob P M.pτ pT h23 (c := M.pτ + M.pτ / b)
      (d := M.pτ + M.pτ / a) (by linarith) (by linarith)
    refine lt_of_lt_of_le this (measure_mono ?_)
    intro ω hω
    obtain ⟨h1, h2⟩ := hω
    simp only [Function.mem_support, Set.indicator_apply, Set.mem_setOf_eq]
    rw [if_pos (by linarith), if_neg (by linarith)]
    linarith
