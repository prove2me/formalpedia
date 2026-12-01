-- Prove2me | solution 1 for BOLDSelect.Balance.sampleCount_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:05:46.046427+00:00
-- url     : https://prove2.me/submissions/11f9b80f-47a8-4272-95e7-c486f0697ad6

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M)
    (x : Fin M) :
    Tendsto (fun n => sampleCount xs n x) atTop atTop ∨
      ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K ∧ xs n ≠ x ∧
        sampleMean θ0 w xs n x =
          if K = 0 then θ0 x else (∑ k ∈ Finset.range K, w x k) / (K : ℝ) := by
  have hmono : Monotone (fun n => sampleCount xs n x) := by
    intro m n hmn
    unfold sampleCount
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))
  have hsucc : ∀ n, sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
    intro n
    unfold sampleCount
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  by_cases hb : BddAbove (range fun n => sampleCount xs n x)
  · right
    have hne : (range fun n => sampleCount xs n x).Nonempty := range_nonempty _
    obtain ⟨n0, hn0⟩ := Nat.sSup_mem hne hb
    set K := sSup (range fun n => sampleCount xs n x)
    have hK : ∀ n ≥ n0, sampleCount xs n x = K := fun n hn =>
      le_antisymm (le_csSup hb ⟨n, rfl⟩) (hn0 ▸ hmono hn)
    refine ⟨K, eventually_atTop.2 ⟨n0, fun n hn => ⟨hK n hn, ?_, ?_⟩⟩⟩
    · intro h
      have := hsucc n
      rw [if_pos h, hK n hn, hK (n + 1) (by omega)] at this
      omega
    · unfold sampleMean
      rw [hK n hn]
  · left
    refine tendsto_atTop_atTop_of_monotone hmono fun K => ?_
    by_contra h
    push Not at h
    exact hb ⟨K, by rintro _ ⟨n, rfl⟩; exact (h n).le⟩

