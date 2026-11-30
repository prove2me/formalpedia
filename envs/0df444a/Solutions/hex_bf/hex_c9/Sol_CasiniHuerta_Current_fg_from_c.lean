-- Prove2me | solution 1 for CasiniHuerta.Current.fg_from_c
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:19.8868+00:00
-- url     : https://prove2.me/submissions/2a8036df-3c80-4660-9740-b520abbd2262

import Mathlib
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction

open CasiniHuerta.Current

theorem solution (D : ℕ) (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l) :
    (ConservationODE D F G ↔
      ∀ l : ℝ, 0 < l → F l = fOfC D (cFunction F G) l ∧ G l = gOfC D (cFunction F G) l) ∧
    ((ConservationODE D F G ∧ (∀ l : ℝ, 0 < l → G l ≤ 2 * F l ∧ 0 ≤ G l) ∧
        ∀ l : ℝ, 0 < l → 0 ≤ cFunction F G l) ↔
      ((∀ l : ℝ, 0 < l → F l = fOfC D (cFunction F G) l ∧ G l = gOfC D (cFunction F G) l) ∧
        ∀ l : ℝ, 0 < l → 0 ≤ cFunction F G l ∧ deriv (cFunction F G) l ≤ 0)) ∧
    (∀ C : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ C l) →
      (∀ l : ℝ, 0 < l → 0 ≤ C l ∧ deriv C l ≤ 0) →
      ConservationODE D (fOfC D C) (gOfC D C) ∧
      (∀ l : ℝ, 0 < l → gOfC D C l ≤ 2 * fOfC D C l ∧ 0 ≤ gOfC D C l) ∧
      (∀ l : ℝ, 0 < l → cFunction (fOfC D C) (gOfC D C) l = C l ∧
        0 ≤ cFunction (fOfC D C) (gOfC D C) l)) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDne : (D : ℝ) - 1 ≠ 0 := by linarith
  have hDpos : 0 < (D : ℝ) - 1 := by linarith
  have hinvpos : 0 < ((D : ℝ) - 1)⁻¹ := inv_pos.mpr hDpos
  -- Part 1
  have P1 : ConservationODE D F G ↔
      ∀ l : ℝ, 0 < l → F l = fOfC D (cFunction F G) l ∧ G l = gOfC D (cFunction F G) l := by
    constructor
    · intro h l hl
      have e := h l hl
      have hlne : l ≠ 0 := hl.ne'
      simp only [fOfC, gOfC, cFunction] at *
      rw [e]
      constructor <;> field_simp <;> ring
    · intro h l hl
      obtain ⟨h1, h2⟩ := h l hl
      have hlne : l ≠ 0 := hl.ne'
      simp only [fOfC, gOfC] at h1 h2
      have key : ((D : ℝ) - 1)⁻¹ * l * deriv (cFunction F G) l = G l - 2 * F l := by
        have : cFunction F G l = G l - F l := rfl
        linarith
      have key2 : deriv (cFunction F G) l = ((D : ℝ) - 1) * (G l - 2 * F l) / l := by
        rw [← key]; field_simp
      rw [key2]; ring
  refine ⟨P1, ?_, ?_⟩
  · constructor
    · rintro ⟨hode, hpos, hc⟩
      refine ⟨P1.mp hode, fun l hl => ⟨hc l hl, ?_⟩⟩
      rw [hode l hl]
      have := (hpos l hl).1
      apply div_nonpos_of_nonpos_of_nonneg _ hl.le
      nlinarith
    · rintro ⟨hfg, hc⟩
      refine ⟨P1.mpr hfg, fun l hl => ?_, fun l hl => (hc l hl).1⟩
      obtain ⟨h1, h2⟩ := hfg l hl
      obtain ⟨c1, c2⟩ := hc l hl
      simp only [fOfC, gOfC] at h1 h2
      have : ((D : ℝ) - 1)⁻¹ * l * deriv (cFunction F G) l ≤ 0 := by
        have : 0 ≤ ((D : ℝ) - 1)⁻¹ * l := by positivity
        nlinarith
      constructor <;> nlinarith
  · intro C _ hC
    have hcf : cFunction (fOfC D C) (gOfC D C) = C := by
      funext l; simp only [cFunction, fOfC, gOfC]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      rw [hcf]
      have hlne : l ≠ 0 := hl.ne'
      simp only [fOfC, gOfC]
      field_simp
      ring
    · intro l hl
      obtain ⟨c1, c2⟩ := hC l hl
      simp only [fOfC, gOfC]
      have : ((D : ℝ) - 1)⁻¹ * l * deriv C l ≤ 0 := by
        have : 0 ≤ ((D : ℝ) - 1)⁻¹ * l := by positivity
        nlinarith
      constructor <;> nlinarith
    · intro l hl
      rw [hcf]
      exact ⟨rfl, (hC l hl).1⟩
