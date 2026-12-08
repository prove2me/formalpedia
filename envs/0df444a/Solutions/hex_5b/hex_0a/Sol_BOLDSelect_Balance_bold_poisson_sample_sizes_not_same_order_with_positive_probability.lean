-- Prove2me | solution 1 for BOLDSelect.Balance.bold_poisson_sample_sizes_not_same_order_with_positive_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:49:47.163346+00:00
-- url     : https://prove2.me/submissions/fb799dd4-e5aa-41bf-9da8-61af872adf5a

import Theorems.hex_48.hex_3a.Thm_BOLDSelect_Balance_bold_poisson_inconsistent_with_positive_probability
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- If one alternative is sampled at most once, the sample sizes are not all of the same order. -/
lemma pp4_not_same_order {M : ℕ} (xs : ℕ → Fin M) (z : Fin M)
    (hz : ∀ n, sampleCount xs n z ≤ 1) :
    ¬ ∀ x y : Fin M, limsup (fun n => (sampleCount xs n x : ℝ≥0∞) /
        (sampleCount xs n y : ℝ≥0∞)) atTop < ⊤ := by
  classical
  intro h
  -- `N_x ≤ N_x / N_z` because `N_z ∈ {0, 1}`
  have hle : ∀ x n, (sampleCount xs n x : ℝ≥0∞) ≤
      (sampleCount xs n x : ℝ≥0∞) / (sampleCount xs n z : ℝ≥0∞) := by
    intro x n
    rcases Nat.lt_or_ge (sampleCount xs n z) 1 with h0 | h1
    · have : sampleCount xs n z = 0 := by omega
      rw [this, Nat.cast_zero]
      by_cases hx : sampleCount xs n x = 0
      · rw [hx]; simp
      · rw [ENNReal.div_zero (by exact_mod_cast hx)]; exact le_top
    · have : sampleCount xs n z = 1 := le_antisymm (hz n) h1
      rw [this, Nat.cast_one, div_one]
  -- each `N_x` is eventually below a finite bound
  have hb : ∀ x, ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ᶠ n in atTop, (sampleCount xs n x : ℝ≥0∞) < c := by
    intro x
    obtain ⟨c, hc1, hc2⟩ := exists_between (h x z)
    exact ⟨c, hc2, (eventually_lt_of_limsup_lt hc1).mono fun n hn => lt_of_le_of_lt (hle x n) hn⟩
  choose c hc hev using hb
  have hK : ∑ x, c x < ⊤ := ENNReal.sum_lt_top.2 fun x _ => hc x
  have h1 : ∀ᶠ n in atTop, ((n : ℕ) : ℝ≥0∞) < ∑ x, c x := by
    filter_upwards [eventually_all.2 hev] with n hn
    rw [← sampleCount_sum xs n, Nat.cast_sum]
    exact ENNReal.sum_lt_sum_of_nonempty
      ⟨⟨0, by
        rcases Nat.eq_zero_or_pos M with hM | hM
        · exact absurd z.2 (by omega)
        · exact hM⟩, Finset.mem_univ _⟩ fun x _ => hn x
  have h2 : ∀ᶠ n in atTop, ∑ x, c x < ((n : ℕ) : ℝ≥0∞) :=
    ENNReal.tendsto_nat_nhds_top.eventually (lt_mem_nhds hK)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact lt_asymm hn1 hn2

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    0 < P {ω | ¬ ∀ x y : Fin M,
      limsup (fun n =>
        (sampleCount (fun m => X m ω) n x : ℝ≥0∞) /
          (sampleCount (fun m => X m ω) n y : ℝ≥0∞)) atTop < ⊤} := by
  have h := (bold_poisson_inconsistent_with_positive_probability hM P Fam hFam μ hμpos W hW θ0 hθ0 X
    hX ⟨0, by omega⟩).1
  refine lt_of_lt_of_le h (measure_mono ?_)
  intro ω hω
  exact pp4_not_same_order (fun m => X m ω) ⟨0, by omega⟩ hω
