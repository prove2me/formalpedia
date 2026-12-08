-- Prove2me | solution 1 for BOLDSelect.Balance.expected_proportion_tendsto_of_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:01:52.617118+00:00
-- url     : https://prove2.me/submissions/243950b4-08c4-47ad-bc40-4fcc0410bdc4

import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma nc_sampleCount_succ {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma nc_count_meas {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Fin M)
    (hXm : ∀ n, Measurable (X n)) (n : ℕ) (x : Fin M) :
    Measurable (fun ω => sampleCount (fun m => X m ω) n x) := by
  induction n with
  | zero => simp only [sampleCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
            exact measurable_const
  | succ n ih =>
    have e : (fun ω => sampleCount (fun m => X m ω) (n + 1) x) =
        fun ω => sampleCount (fun m => X m ω) n x + if X n ω = x then 1 else 0 :=
      funext fun ω => nc_sampleCount_succ _ n x
    rw [e]
    exact ih.add (Measurable.ite (hXm n (measurableSet_singleton x)) measurable_const
      measurable_const)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n)) (α : Fin M → ℝ)
    (h : ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)))
    (x : Fin M) :
    Tendsto (fun n => ∫ ω, (sampleCount (fun m => X m ω) n x : ℝ) / n ∂P) atTop (𝓝 (α x)) := by
  have hc : (∫ _ω, α x ∂P) = α x := by simp
  rw [← hc]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · exact ((measurable_from_top.comp (nc_count_meas X hXm n x)).div_const _).aestronglyMeasurable
  · have hle : sampleCount (fun m => X m ω) n x ≤ n := by
      unfold sampleCount
      exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp
    · rw [div_le_one (by exact_mod_cast hn)]
      exact_mod_cast hle
  · filter_upwards [h] with ω hω using hω x
