-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_7_bad_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:50:41.637281+00:00
-- url     : https://prove2.me/submissions/94ae017f-1a76-4cce-9be8-b550e799f39d

import Mathlib

open MeasureTheory

open scoped Classical in

theorem solution (B : Set ℝ) (hB : MeasurableSet B) (L : ℝ) (hL : 0 < L) :
    MeasureTheory.volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ MeasureTheory.volume (B ∩ Set.Icc x (x + L))}
        ≤ 2 * MeasureTheory.volume B ∧
    MeasureTheory.volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ MeasureTheory.volume (B ∩ Set.Icc x (x + L))} +
      MeasureTheory.volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ MeasureTheory.volume (B ∩ Set.Icc (x - L) x)}
        ≤ 4 * MeasureTheory.volume B := by
  have key : ∀ a : ℝ, volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ volume (B ∩ Set.Icc (x + a) (x + a + L))}
      ≤ 2 * volume B := by
    intro a
    set S : Set (ℝ × ℝ) := {p | p.2 ∈ B ∧ p.1 + a ≤ p.2 ∧ p.2 ≤ p.1 + a + L} with hS
    have hSm : MeasurableSet S := by
      refine (hB.preimage measurable_snd).inter ?_
      exact (measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + a) measurable_snd).inter
        (measurableSet_le measurable_snd (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + a + L))
    have hslice1 : ∀ x : ℝ, Prod.mk x ⁻¹' S = B ∩ Set.Icc (x + a) (x + a + L) := by
      intro x; ext y; simp only [hS, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]; rfl
    have hslice2 : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' S) = if y ∈ B then ENNReal.ofReal L else 0 := by
      intro y
      by_cases hy : y ∈ B
      · have : (fun x : ℝ => (x, y)) ⁻¹' S = Set.Icc (y - a - L) (y - a) := by
          ext x; simp only [hS, Set.mem_preimage, Set.mem_Icc]
          change (y ∈ B ∧ x + a ≤ y ∧ y ≤ x + a + L) ↔ _
          constructor
          · rintro ⟨_, h1, h2⟩; constructor <;> linarith
          · rintro ⟨h1, h2⟩; exact ⟨hy, by linarith, by linarith⟩
        rw [this, Real.volume_Icc, if_pos hy]; congr 1; ring
      · have : (fun x : ℝ => (x, y)) ⁻¹' S = ∅ := by
          ext x; simp only [hS, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          change ¬ (y ∈ B ∧ _)
          exact fun h => hy h.1
        rw [this, if_neg hy]; simp
    have hint : ∫⁻ x, volume (B ∩ Set.Icc (x + a) (x + a + L)) = ENNReal.ofReal L * volume B := by
      have e1 := Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hSm
      have e2 := Measure.prod_apply_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) hSm
      simp_rw [hslice1] at e1
      rw [← e1, e2]
      simp_rw [hslice2]
      have : (fun y : ℝ => if y ∈ B then ENNReal.ofReal L else 0) = B.indicator (fun _ => ENNReal.ofReal L) := by
        ext y; by_cases hy : y ∈ B <;> simp [hy]
      rw [this, lintegral_indicator_const hB]
    have hmeas : Measurable fun x : ℝ => volume (B ∩ Set.Icc (x + a) (x + a + L)) := by
      have := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hSm
      simpa only [hslice1] using this
    have hne : ENNReal.ofReal (L / 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    calc volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ volume (B ∩ Set.Icc (x + a) (x + a + L))}
        ≤ (∫⁻ x, volume (B ∩ Set.Icc (x + a) (x + a + L))) / ENNReal.ofReal (L / 2) :=
          meas_ge_le_lintegral_div hmeas.aemeasurable hne ENNReal.ofReal_ne_top
      _ = 2 * volume B := by
          rw [hint]
          have hL2 : ENNReal.ofReal L = ENNReal.ofReal (L / 2) * 2 := by
            rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by linarith)]
            congr 1; ring
          rw [hL2, mul_assoc, mul_comm, mul_div_assoc, ENNReal.div_self hne ENNReal.ofReal_ne_top, mul_one]
  refine ⟨by simpa using key 0, ?_⟩
  have h1 : volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ volume (B ∩ Set.Icc x (x + L))} ≤ 2 * volume B := by
    simpa using key 0
  have h2 : volume {x : ℝ | ENNReal.ofReal (L / 2) ≤ volume (B ∩ Set.Icc (x - L) x)} ≤ 2 * volume B := by
    have := key (-L)
    simp only [← sub_eq_add_neg, sub_add_cancel] at this
    exact this
  calc _ ≤ 2 * volume B + 2 * volume B := add_le_add h1 h2
    _ = 4 * volume B := by rw [← add_mul]; norm_num
