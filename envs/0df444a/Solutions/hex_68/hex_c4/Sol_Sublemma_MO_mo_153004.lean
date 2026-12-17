-- Prove2me | solution 1 for Sublemma.MO.mo_153004
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:39:58.768487+00:00
-- url     : https://prove2.me/submissions/6ca66cf6-26f5-4772-9378-caf9c58b269b

import Mathlib
import Definitions.hex_9a.hex_69.Def_Sublemma_Rem_mo_153004

set_option autoImplicit false

open Problem
open MeasureTheory Set
open scoped ENNReal

open MeasureTheory Set
open scoped ENNReal

 theorem solution :
    (∀ x y : ℝ, 0 < y →
      HasDerivAt (green x y) (y / (Real.pi * (x^2 + y^2))) 0) ∧
    (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))) = ∞ := by
  constructor
  · intro x y hy
    have hpos : 0 < x^2 + y^2 := by positivity
    have hp : HasDerivAt (fun t : ℝ => x^2 + (y+t)^2) (2*y) 0 := by
      apply ((((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).const_add (x^2)).congr_deriv
      norm_num [id]
    have hm : HasDerivAt (fun t : ℝ => x^2 + (y-t)^2) (-2*y) 0 := by
      apply ((((hasDerivAt_id (0 : ℝ)).const_sub y).pow 2).const_add (x^2)).congr_deriv
      norm_num [id]
    have hd := ((hp.log (by simpa using hpos.ne')).sub
      (hm.log (by simpa using hpos.ne'))).div_const (4 * Real.pi)
    apply hd.congr_deriv
    simp only [add_zero, sub_zero]
    field_simp
    <;> ring
  · apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    let R : ℝ := 5 * Real.pi * ((r : ℝ) + 1)
    have hR : 0 < R := by dsimp [R]; positivity
    let B : Set (ℝ × ℝ) := Icc R (2*R) ×ˢ Icc 0 R
    let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))
    let c : ℝ := R / (5 * Real.pi * R^2)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hB : B ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
      rintro p ⟨hp, _⟩
      exact ⟨hR.trans_le hp.1, mem_univ _⟩
    have hbound : ∀ p ∈ B, ENNReal.ofReal c ≤ f p := by
      rintro p ⟨⟨h₁,h₂⟩, ⟨h₃,h₄⟩⟩
      have h₅ := hR.trans_le h₁
      have hd : 0 < Real.pi * (p.2^2 + p.1^2) := by positivity
      have hd' : 0 < 5 * Real.pi * R^2 := by positivity
      have hs1 : p.1^2 ≤ (2*R)^2 := by gcongr
      have hs2 : p.2^2 ≤ R^2 := by gcongr
      apply ENNReal.ofReal_le_ofReal
      dsimp [c]
      apply (div_le_div_iff₀ hd' hd).2
      calc
        R * (Real.pi * (p.2^2 + p.1^2)) ≤ R * (5 * Real.pi * R^2) := by
          apply mul_le_mul_of_nonneg_left _ hR.le
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hs2 hs1) Real.pi_pos.le]
        _ ≤ p.1 * (5 * Real.pi * R^2) := mul_le_mul_of_nonneg_right h₁ hd'.le
    have hvol : volume B = ENNReal.ofReal R * ENNReal.ofReal R := by
      change (volume.prod volume) (Icc R (2*R) ×ˢ Icc 0 R) = _
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero]
      congr 2
      ring
    change (r : ℝ≥0∞) ≤ ∫⁻ p in Ioi 0 ×ˢ (univ : Set ℝ), f p
    calc
      (r : ℝ≥0∞) ≤ ENNReal.ofReal (c * R * R) := by
        have he : c * R * R = (r : ℝ) + 1 := by
          have he' : c * R * R = R / (5 * Real.pi) := by
            dsimp [c]
            field_simp [Real.pi_ne_zero, hR.ne'] <;> ring
          rw [he']
          dsimp [R]
          field_simp [Real.pi_ne_zero]
        rw [he, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ∫⁻ _ in B, ENNReal.ofReal c := by
        rw [setLIntegral_const, hvol, ENNReal.ofReal_mul (mul_nonneg hc hR.le),
          ENNReal.ofReal_mul hc, mul_assoc]
      _ ≤ ∫⁻ p in B, f p :=
        lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) hbound)
      _ ≤ _ := lintegral_mono_set hB
