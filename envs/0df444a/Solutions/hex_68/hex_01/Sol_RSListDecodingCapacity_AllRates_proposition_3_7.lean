-- Prove2me | solution 1 for RSListDecodingCapacity.AllRates.proposition_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:20:54.821463+00:00
-- url     : https://prove2.me/submissions/2684bb08-f3c1-4761-99c8-69c36184145c

import Mathlib
import Definitions.hex_07.hex_c2.Def_RSListDecodingCapacity_AllRates_Simplices

namespace RSListDecodingCapacity.AllRates

theorem ms37_sum (d : ℕ) (hd : 1 ≤ d) :
    ∑ i : Fin (d - 1), ((i : ℕ) + 1 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1)) (d - 1)]
  have h := Finset.sum_range_id_mul_two d
  have h2 : ∑ i ∈ Finset.range (d - 1), ((i : ℝ) + 1) = ∑ i ∈ Finset.range d, (i : ℝ) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.add_sub_cancel]
    simp
  rw [h2]
  have h3 : (∑ i ∈ Finset.range d, (i : ℝ)) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
    have : ((∑ i ∈ Finset.range d, i : ℕ) : ℝ) * 2 = ((d * (d - 1) : ℕ) : ℝ) := by
      rw [← h]; push_cast; ring
    push_cast [Nat.cast_sub hd] at this
    linarith
  linarith

end RSListDecodingCapacity.AllRates

open RSListDecodingCapacity.AllRates

theorem solution (d : ℕ) (hd : 1 ≤ d) (z : ℤ) :
    simplexS d z ⊆ latticeCubeUnion d z ∧
      latticeCubeUnion d z ⊆ simplexS d ((z : ℝ) + (d : ℝ) * ((d : ℝ) - 1) / 2) := by
  constructor
  · intro x hx
    obtain ⟨hx0, hxs⟩ := hx
    simp only [latticeCubeUnion, Set.mem_iUnion]
    refine ⟨fun i => ⌊x i⌋₊, ?_, ?_⟩
    · refine le_trans ?_ hxs
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left (Nat.floor_le (hx0 i))
      positivity
    · intro i
      exact ⟨Nat.floor_le (hx0 i), Nat.lt_floor_add_one (x i)⟩
  · intro x hx
    simp only [latticeCubeUnion, Set.mem_iUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    refine ⟨fun i => le_trans (Nat.cast_nonneg _) (hxu i).1, ?_⟩
    calc ∑ i : Fin (d - 1), ((i : ℕ) + 1 : ℝ) * x i
        ≤ ∑ i : Fin (d - 1), (((i : ℕ) + 1 : ℝ) * (u i : ℝ) + ((i : ℕ) + 1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro i _
          have := (hxu i).2
          have hp : (0 : ℝ) < (i : ℕ) + 1 := by positivity
          nlinarith
      _ = ∑ i : Fin (d - 1), ((i : ℕ) + 1 : ℝ) * (u i : ℝ) + ∑ i : Fin (d - 1), ((i : ℕ) + 1 : ℝ) :=
          Finset.sum_add_distrib
      _ ≤ (z : ℝ) + (d : ℝ) * ((d : ℝ) - 1) / 2 := by rw [ms37_sum d hd]; linarith

