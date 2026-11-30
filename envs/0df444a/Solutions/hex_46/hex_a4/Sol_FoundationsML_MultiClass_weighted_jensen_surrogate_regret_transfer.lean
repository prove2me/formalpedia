-- Prove2me | solution 1 for FoundationsML.MultiClass.weighted_jensen_surrogate_regret_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:26.286252+00:00
-- url     : https://prove2.me/submissions/608a8f13-e58e-4fc3-8e79-7d0d79709129

import Mathlib

open MeasureTheory

theorem solution {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (e v D : X → ℝ) (ζ : ℝ → ℝ)
    (he0 : ∀ x, 0 ≤ e x) (hv : ∀ x, 0 < v x) (hv1 : ∫ x, v x ∂μ = 1)
    (hei : Integrable e μ) (hvi : Integrable v μ) (hDi : Integrable D μ)
    (hζi : Integrable (fun x => v x * ζ (e x / v x)) μ)
    (hconv : ConvexOn ℝ (Set.Ici 0) ζ)
    (hpt : ∀ x, v x * ζ (e x / v x) ≤ D x) :
    ζ (∫ x, e x ∂μ) ≤ ∫ x, D x ∂μ := by
  set m := ∫ x, e x ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg he0
  have hstep : ζ m ≤ ∫ x, v x * ζ (e x / v x) ∂μ := by
    rcases hm0.lt_or_eq with hmpos | hmz
    · -- supporting line at the interior point m
      set S : Set ℝ := (fun z => (ζ m - ζ z) / (m - z)) '' Set.Ico 0 m
      have hSne : S.Nonempty := ⟨_, 0, ⟨le_refl 0, hmpos⟩, rfl⟩
      have hSbdd : BddAbove S := by
        refine ⟨(ζ (m + 1) - ζ m) / (m + 1 - m), ?_⟩
        rintro _ ⟨z, ⟨hz0, hzm⟩, rfl⟩
        exact hconv.slope_mono_adjacent (Set.mem_Ici.2 hz0) (Set.mem_Ici.2 (by linarith)) hzm
          (by linarith)
      set a := sSup S
      have hline : ∀ z, 0 ≤ z → ζ m + a * (z - m) ≤ ζ z := by
        intro z hz
        rcases lt_trichotomy z m with hzm | hzm | hzm
        · have h1 : (ζ m - ζ z) / (m - z) ≤ a := le_csSup hSbdd ⟨z, ⟨hz, hzm⟩, rfl⟩
          have hpos : 0 < m - z := by linarith
          rw [div_le_iff₀ hpos] at h1
          nlinarith
        · subst hzm; simp
        · have h1 : a ≤ (ζ z - ζ m) / (z - m) := by
            refine csSup_le hSne ?_
            rintro _ ⟨y, ⟨hy0, hym⟩, rfl⟩
            exact hconv.slope_mono_adjacent (Set.mem_Ici.2 hy0) (Set.mem_Ici.2 hz) hym hzm
          have hpos : 0 < z - m := by linarith
          rw [le_div_iff₀ hpos] at h1
          nlinarith
      have hpt2 : ∀ x, ζ m * v x + a * e x - a * m * v x ≤ v x * ζ (e x / v x) := by
        intro x
        have h := hline (e x / v x) (div_nonneg (he0 x) (hv x).le)
        have hvx := hv x
        have : v x * (ζ m + a * (e x / v x - m)) = ζ m * v x + a * e x - a * m * v x := by
          field_simp; ring
        nlinarith [mul_le_mul_of_nonneg_left h hvx.le]
      have i1 : Integrable (fun x => ζ m * v x + a * e x) μ := (hvi.const_mul _).add (hei.const_mul _)
      have i2 : Integrable (fun x => a * m * v x) μ := hvi.const_mul _
      have hint : Integrable (fun x => ζ m * v x + a * e x - a * m * v x) μ := i1.sub i2
      have := integral_mono hint hζi hpt2
      have hI : ∫ x, (ζ m * v x + a * e x - a * m * v x) ∂μ = ζ m := by
        rw [integral_sub i1 i2, integral_add (hvi.const_mul _) (hei.const_mul _), integral_const_mul,
          integral_const_mul, integral_const_mul, hv1, ← hm]; ring
      linarith
    · -- m = 0: e = 0 a.e.
      have hae : e =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg he0 hei).1 hmz.symm
      have hcongr : (fun x => v x * ζ (e x / v x)) =ᵐ[μ] fun x => v x * ζ 0 := by
        filter_upwards [hae] with x hx
        simp [hx]
      rw [integral_congr_ae hcongr, integral_mul_const, hv1, one_mul, ← hmz]
  exact hstep.trans (integral_mono hζi hDi hpt)
