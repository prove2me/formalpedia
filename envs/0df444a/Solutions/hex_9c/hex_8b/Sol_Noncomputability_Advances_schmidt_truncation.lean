-- Prove2me | solution 1 for Noncomputability.Advances.schmidt_truncation
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:21:15.694493+00:00
-- url     : https://prove2.me/submissions/836e0591-cc72-4fc2-9ce7-073457e3714d

import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Definitions.hex_9f.hex_2f.Def_NCAnalytic

/- Advances.Decay.SchmidtMaximum -/
section
/-! The two maxima in the Schmidt truncation formula for a fixed unit vector. -/

namespace Noncomputability.Advances
open Nonadditivity.Entropy Finset
open scoped Matrix

variable {E B : Type} [Fintype E] [Fintype B] [DecidableEq E]

/-- For a fixed unit vector, the largest squared overlap with a unit vector
of rank at most `K` is exactly the largest mass of at most `K` eigenvalues.
Both maxima are attained, including when `K` exceeds the ambient dimension. -/
theorem schmidt_truncation (X : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (K : ℕ) (hK : 0 < K) :
    ∃ m : ℝ, 0 < m ∧
      IsGreatest {x : ℝ | ∃ s : Finset E, s.card ≤ K ∧ ∑ i ∈ s, ρ.weights i = x} m ∧
      IsGreatest {x : ℝ | ∃ Y : Matrix E B ℂ, Y.rank ≤ K ∧ (Y * Yᴴ).trace = 1 ∧
        Complex.normSq (X * Yᴴ).trace = x} m := by
  let S := univ.powerset.filter (fun s : Finset E => s.card ≤ K)
  have hmem (s : Finset E) : s ∈ S ↔ s.card ≤ K := by simp [S]
  have hne : S.Nonempty := ⟨∅, (hmem ∅).mpr (by simp)⟩
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image (fun s => ∑ i ∈ s, ρ.weights i) hne
  have hpos : 0 < ∑ i ∈ s, ρ.weights i := by
    by_contra! h
    have hi (i : E) : ρ.weights i ≤ 0 := by
      have hm := hmax {i} ((hmem _).mpr (by rw [card_singleton]; exact hK))
      exact (by simpa using hm : ρ.weights i ≤ ∑ j ∈ s, ρ.weights j).trans h
    have hzero : ∑ i, ρ.weights i ≤ 0 := sum_nonpos fun i _ => hi i
    rw [ρ.weights_sum] at hzero
    exact one_pos.not_ge hzero
  have hcard := (hmem s).mp hs
  obtain ⟨Y, hr, hnorm, hval⟩ := schmidt_lower X ρ hρ s hpos
  refine ⟨_, hpos, ⟨⟨s, hcard, rfl⟩, ?_⟩, ⟨⟨Y, hr.trans hcard, hnorm, hval⟩, ?_⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hmax t ((hmem t).mpr ht)
  · rintro _ ⟨W, hw, hw₁, rfl⟩
    obtain ⟨t, ht, hle⟩ := schmidt_upper X W ρ hρ K hw
    rw [hw₁, Complex.one_re, mul_one] at hle
    exact hle.trans (hmax t ((hmem t).mpr ht))

end Noncomputability.Advances
end

open Nonadditivity.Entropy
open scoped Matrix

theorem solution : ∀ {E B : Type} [Fintype E] [Fintype B] [DecidableEq E] (X : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (K : ℕ) (hK : 0 < K),
    ∃ m : ℝ, 0 < m ∧
      IsGreatest {x : ℝ | ∃ s : Finset E, s.card ≤ K ∧ ∑ i ∈ s, ρ.weights i = x} m ∧
      IsGreatest {x : ℝ | ∃ Y : Matrix E B ℂ, Y.rank ≤ K ∧ (Y * Yᴴ).trace = 1 ∧
        Complex.normSq (X * Yᴴ).trace = x} m :=
  @Noncomputability.Advances.schmidt_truncation
