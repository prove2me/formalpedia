-- Prove2me | solution 1 for GMCPBandit.Regret.explore_count_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:12:23.441463+00:00
-- url     : https://prove2.me/submissions/807ac219-9ca4-4c94-a493-048d561bd72b

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_52.hex_58.Thm_GMCPBandit_Regret_indep_unit_sum_tails

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma cnt_sum_range_eq_Icc (f : ℕ → ℝ) (T : ℕ) :
    ∑ j ∈ Finset.range T, f (j + 1) = ∑ t ∈ Finset.Icc 1 T, f t := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private lemma cnt_prob_V {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hVA : IsExplorationCoins P V A) (t : ℕ)
    (ht : 1 ≤ t) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    P (V t ⁻¹' Set.Iic c) = ENNReal.ofReal c := by
  rw [← Measure.map_apply (hVA.measurable_V t ht) measurableSet_Iic,
    hVA.law_V t ht, Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hc1⟩
  rw [this, Real.volume_Icc, sub_zero]

end GMCPBandit.Regret

open GMCPBandit.Regret

open Classical in
/-- the number of forced-exploration rounds among `1, …, T` -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hVA : IsExplorationCoins P V A) (t0 : ℝ) (ht0 : 0 ≤ t0) (T : ℕ) (m : ℝ)
    (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) ≤ m) (a : ℝ) :
    P.real {ω | a ≤ (((Finset.Icc 1 T).filter (fun s => explore t0 (fun s => V s ω) s)).card : ℝ)} ≤
      Real.exp (2 * m - a) := by
  classical
  set c : ℕ → ℝ := fun j => min 1 (t0 / ((j + 1 : ℕ) : ℝ)) with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => le_min zero_le_one (by positivity)
  have hc1 : ∀ j, c j ≤ 1 := fun j => min_le_left _ _
  set G : ℕ → ℝ × Fin K → ℝ := fun j p => if p.1 ≤ c j then 1 else 0 with hG
  have hGm : ∀ j, Measurable (G j) := by
    intro j
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
      measurable_const
  set Y : ℕ → Ω → ℝ := fun j ω => G j (V (j + 1) ω, A (j + 1) ω) with hY
  have hind : iIndepFun Y P := hVA.iIndep_time.comp G hGm
  have hYm : ∀ j, Measurable (Y j) := fun j =>
    (hGm j).comp ((hVA.measurable_V _ (by omega)).prodMk (hVA.measurable_A _ (by omega)))
  have h01 : ∀ j ω, 0 ≤ Y j ω ∧ Y j ω ≤ 1 := by
    intro j ω; simp only [hY, hG]; split_ifs <;> norm_num
  have hEY : ∀ j, ∫ ω, Y j ω ∂P = c j := by
    intro j
    have hset : Y j = (V (j + 1) ⁻¹' Set.Iic (c j)).indicator 1 := by
      funext ω
      simp only [hY, hG, Set.indicator, Set.mem_preimage, Set.mem_Iic, Pi.one_apply]
    have hms : MeasurableSet (V (j + 1) ⁻¹' Set.Iic (c j)) :=
      (hVA.measurable_V _ (by omega)) measurableSet_Iic
    rw [hset, integral_indicator_one hms, measureReal_def,
      cnt_prob_V P V A hVA (j + 1) (by omega) (c j) (hc0 j) (hc1 j), ENNReal.toReal_ofReal (hc0 j)]
  have hsumE : ∑ j ∈ Finset.range T, ∫ ω, Y j ω ∂P = ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) := by
    simp_rw [hEY, hc]
    exact cnt_sum_range_eq_Icc (fun s => min 1 (t0 / (s : ℝ))) T
  have hcard : ∀ ω, (((Finset.Icc 1 T).filter (fun s => explore t0 (fun s => V s ω) s)).card : ℝ) =
      ∑ j ∈ Finset.range T, Y j ω := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    rw [← cnt_sum_range_eq_Icc (fun s => ((if explore t0 (fun s => V s ω) s then 1 else 0 :
      ℕ) : ℝ)) T]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hY, hG, hc, explore]
    by_cases h : V (j + 1) ω ≤ min 1 (t0 / ((j + 1 : ℕ) : ℝ))
    · simp [h]
    · simp [h]
  have h := (indep_unit_sum_tails P Y hind hYm h01 (Finset.range T)).2 m a (hsumE.le.trans hm)
  simp_rw [hcard]
  exact h

