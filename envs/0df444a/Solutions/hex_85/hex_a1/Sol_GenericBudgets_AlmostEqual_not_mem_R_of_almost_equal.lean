-- Prove2me | solution 1 for GenericBudgets.AlmostEqual.not_mem_R_of_almost_equal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:45.476153+00:00
-- url     : https://prove2.me/submissions/f51a615e-97a6-4559-94b1-e392482e5b43

import Mathlib
import Definitions.hex_a7.hex_47.Def_GenericBudgets_AlmostEqual_Setting

open Finset
open GenericBudgets.AlmostEqual

namespace GenericBudgets.AlmostEqual

lemma budget_valuation_le_one {n : ℕ} {w : Finset (Fin n) → ℝ}
    (hw : IsStandardValuation w) (S : Finset (Fin n)) : w S ≤ 1 := by
  by_cases hS : S = Finset.univ
  · simp [hS, hw.normalized]
  · have hlt : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩
    have hltval : w S < w Finset.univ := hw.monotone S Finset.univ hlt
    simpa [hw.normalized] using le_of_lt hltval

end GenericBudgets.AlmostEqual

open GenericBudgets.AlmostEqual

theorem solution {m : ℕ} (v : Fin 2 → Finset (Fin m) → ℝ)
    (hv : ∀ i, IsStandardValuation (v i)) :
    ∀ i : Fin 2, ∃ δ > 0, ∀ b : Fin 2 → ℝ, (∀ j, 0 < b j) → b 0 + b 1 = 1 →
      b 1 < b 0 → b 0 - b 1 ≤ δ → ¬ InR v b i := by
  intro i
  fin_cases i
  · -- agent 0
    classical
    let C : (Fin m → Fin 2) × (Fin m → Fin 2) → ℝ := fun q =>
      v 0 (bundle q.2 0) /
        (1 - v 0 (bundle q.1 0) + v 0 (bundle q.2 0))
    let E : (Fin m → Fin 2) × (Fin m → Fin 2) → ℝ := fun q => C q - 1 / 2
    let P : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)) := Finset.univ
    let U : Finset ℝ := (P.image E).filter (fun x => 0 < x)
    refine ⟨if h : U.Nonempty then U.min' h else 1, ?_, ?_⟩
    · split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.min'_mem U h)).2
      · norm_num
    · intro b hbpos hsum hb1lt hclose hR
      dsimp [InR] at hR
      rcases hR with ⟨σ, σ', _hpoσ, _hpoσ', hlt, _hcons, heq⟩
      set a : ℝ := v 0 (bundle σ 0)
      set d : ℝ := v 0 (bundle σ' 0)
      set D : ℝ := 1 - a + d
      have heq' : b 0 * (1 - a) = (1 - b 0) * d := by
        simpa [a, d] using heq
      have ha_lt_d : a < d := by simpa [a, d] using hlt
      have hd_le_one : d ≤ 1 := by
        simpa [d] using budget_valuation_le_one (hv 0) (bundle σ' 0)
      have hd_nonneg : 0 ≤ d := by
        simpa [d] using (hv 0).nonneg (bundle σ' 0)
      have hDpos : 0 < D := by
        dsimp [D]
        linarith only [ha_lt_d]
      have hlin : b 0 * D = d := by
        dsimp [D]
        calc
          b 0 * (1 - a + d) = b 0 * (1 - a) + b 0 * d := by ring
          _ = (1 - b 0) * d + b 0 * d := by rw [heq']
          _ = d := by ring
      have hDne : D ≠ 0 := ne_of_gt hDpos
      have hb0cD : b 0 = d / D := by
        rw [eq_div_iff hDne]
        exact hlin
      have hb0C : b 0 = C (σ, σ') := by
        rw [show C (σ, σ') = d / D by simp [C, D, a, d]]
        exact hb0cD
      have hb0_gt : (1 / 2 : ℝ) < b 0 := by linarith
      have he_mem : E (σ, σ') ∈ U := by
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨(σ, σ'), by simp [P], rfl⟩
        · change 0 < C (σ, σ') - 1 / 2
          rw [← hb0C]
          linarith
      have hne : U.Nonempty := ⟨E (σ, σ'), he_mem⟩
      rw [dif_pos hne] at hclose
      have hmin : U.min' hne ≤ E (σ, σ') :=
        Finset.min'_le U (E (σ, σ')) he_mem
      have he_val : E (σ, σ') = b 0 - 1 / 2 := by
        change C (σ, σ') - 1 / 2 = b 0 - 1 / 2
        rw [← hb0C]
      linarith only [hmin, he_val, hsum, hclose, hb1lt]
  · -- agent 1
    classical
    let C : (Fin m → Fin 2) × (Fin m → Fin 2) → ℝ := fun q =>
      v 1 (bundle q.2 1) /
        (1 - v 1 (bundle q.1 1) + v 1 (bundle q.2 1))
    let E : (Fin m → Fin 2) × (Fin m → Fin 2) → ℝ := fun q => 1 / 2 - C q
    let P : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)) := Finset.univ
    let U : Finset ℝ := (P.image E).filter (fun x => 0 < x)
    refine ⟨if h : U.Nonempty then U.min' h else 1, ?_, ?_⟩
    · split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.min'_mem U h)).2
      · norm_num
    · intro b hbpos hsum hb1lt hclose hR
      dsimp [InR] at hR
      rcases hR with ⟨σ, σ', _hpoσ, _hpoσ', hlt, _hcons, heq⟩
      set a : ℝ := v 1 (bundle σ 1)
      set d : ℝ := v 1 (bundle σ' 1)
      set D : ℝ := 1 - a + d
      have heq' : b 1 * (1 - a) = (1 - b 1) * d := by
        simpa [a, d] using heq
      have ha_lt_d : a < d := by simpa [a, d] using hlt
      have hd_le_one : d ≤ 1 := by
        simpa [d] using budget_valuation_le_one (hv 1) (bundle σ' 1)
      have hd_nonneg : 0 ≤ d := by
        simpa [d] using (hv 1).nonneg (bundle σ' 1)
      have hDpos : 0 < D := by
        dsimp [D]
        linarith only [ha_lt_d]
      have hlin : b 1 * D = d := by
        dsimp [D]
        calc
          b 1 * (1 - a + d) = b 1 * (1 - a) + b 1 * d := by ring
          _ = (1 - b 1) * d + b 1 * d := by rw [heq']
          _ = d := by ring
      have hDne : D ≠ 0 := ne_of_gt hDpos
      have hb1cD : b 1 = d / D := by
        rw [eq_div_iff hDne]
        exact hlin
      have hb1C : b 1 = C (σ, σ') := by
        rw [show C (σ, σ') = d / D by simp [C, D, a, d]]
        exact hb1cD
      have hb1_lt : b 1 < (1 / 2 : ℝ) := by linarith
      have he_mem : E (σ, σ') ∈ U := by
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨(σ, σ'), by simp [P], rfl⟩
        · change 0 < 1 / 2 - C (σ, σ')
          rw [← hb1C]
          linarith
      have hne : U.Nonempty := ⟨E (σ, σ'), he_mem⟩
      rw [dif_pos hne] at hclose
      have hmin : U.min' hne ≤ E (σ, σ') :=
        Finset.min'_le U (E (σ, σ')) he_mem
      have he_val : E (σ, σ') = 1 / 2 - b 1 := by
        change 1 / 2 - C (σ, σ') = 1 / 2 - b 1
        rw [← hb1C]
      linarith only [hmin, he_val, hsum, hclose, hb1lt]
