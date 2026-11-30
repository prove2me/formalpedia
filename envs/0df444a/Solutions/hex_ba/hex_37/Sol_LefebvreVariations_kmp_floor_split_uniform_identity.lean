-- Prove2me | solution 1 for LefebvreVariations.kmp_floor_split_uniform_identity
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:10:42.097486+00:00
-- url     : https://prove2.me/submissions/83c001ec-8920-434a-ad38-fc730da2ebd2

import Mathlib
open MeasureTheory

lemma level_set (N z : ℕ) (hz : z ≤ N) :
    volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((N : ℝ) + 1) * ξ⌋₊ = z} =
      ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hset : {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((N : ℝ) + 1) * ξ⌋₊ = z} =
      Set.Ico ((z : ℝ) / ((N : ℝ) + 1)) (((z : ℝ) + 1) / ((N : ℝ) + 1)) := by
    ext ξ
    simp only [Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h0, h1⟩, hf⟩
      have hx : 0 ≤ ((N : ℝ) + 1) * ξ := by positivity
      rw [Nat.floor_eq_iff hx] at hf
      constructor
      · rw [div_le_iff₀ hN]; linarith [hf.1]
      · rw [lt_div_iff₀ hN]; linarith [hf.2]
    · rintro ⟨h0, h1⟩
      rw [div_le_iff₀ hN] at h0
      rw [lt_div_iff₀ hN] at h1
      have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
      have hzN : (z : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hz
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [Nat.floor_eq_iff (by nlinarith)]
      constructor <;> linarith
  rw [hset, Real.volume_Ico]
  congr 1
  field_simp
  ring

lemma floor_diff (B D : ℕ) (hBD : D ≤ B) (ξ : ℝ) (h0 : 0 ≤ ξ) (h1 : ξ < 1) :
    ⌊((D : ℝ) + 1) * ξ⌋₊ ≤ ⌊((B : ℝ) + 1) * ξ⌋₊ ∧
      ⌊((B : ℝ) + 1) * ξ⌋₊ ≤ ⌊((D : ℝ) + 1) * ξ⌋₊ + (B - D) := by
  have hBDr : (D : ℝ) ≤ B := by exact_mod_cast hBD
  constructor
  · apply Nat.floor_le_floor; nlinarith
  · have ha := Nat.floor_le (show 0 ≤ ((B : ℝ) + 1) * ξ by positivity)
    have hb := Nat.lt_floor_add_one (((D : ℝ) + 1) * ξ)
    have key : (⌊((B : ℝ) + 1) * ξ⌋₊ : ℝ) < ⌊((D : ℝ) + 1) * ξ⌋₊ + 1 + ((B : ℝ) - D) := by
      nlinarith
    have : (⌊((B : ℝ) + 1) * ξ⌋₊ : ℝ) < ((⌊((D : ℝ) + 1) * ξ⌋₊ + (B - D) : ℕ) : ℝ) + 1 := by
      push_cast [hBD]; linarith
    exact_mod_cast Nat.lt_add_one_iff.mp (by exact_mod_cast this)

theorem solution (B D : ℕ) :
    (∀ z : ℕ, z ≤ B →
        volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((B : ℝ) + 1) * ξ⌋₊ = z} =
          ENNReal.ofReal (1 / ((B : ℝ) + 1))) ∧
      (∀ z : ℕ, z ≤ D →
        volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((D : ℝ) + 1) * ξ⌋₊ = z} =
          ENNReal.ofReal (1 / ((D : ℝ) + 1))) ∧
      ∀ ξ ∈ Set.Ico (0 : ℝ) 1,
        |((⌊((B : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ) - ((⌊((D : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ)| +
          |((B : ℤ) - ((⌊((B : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ)) -
            ((D : ℤ) - ((⌊((D : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ))| =
          |(B : ℤ) - (D : ℤ)| := by
  refine ⟨fun z hz => level_set B z hz, fun z hz => level_set D z hz, ?_⟩
  rintro ξ ⟨h0, h1⟩
  rcases le_total D B with hBD | hBD
  · obtain ⟨ha, hb⟩ := floor_diff B D hBD ξ h0 h1
    set a := ⌊((B : ℝ) + 1) * ξ⌋₊
    set b := ⌊((D : ℝ) + 1) * ξ⌋₊
    have : (b : ℤ) ≤ a := by exact_mod_cast ha
    have : (a : ℤ) ≤ b + ((B : ℤ) - D) := by
      have := hb; zify [hBD] at this; linarith
    have hD : (D : ℤ) ≤ B := by exact_mod_cast hBD
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · obtain ⟨ha, hb⟩ := floor_diff D B hBD ξ h0 h1
    set a := ⌊((B : ℝ) + 1) * ξ⌋₊
    set b := ⌊((D : ℝ) + 1) * ξ⌋₊
    have : (a : ℤ) ≤ b := by exact_mod_cast ha
    have : (b : ℤ) ≤ a + ((D : ℤ) - B) := by
      have := hb; zify [hBD] at this; linarith
    have hD : (B : ℤ) ≤ D := by exact_mod_cast hBD
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
