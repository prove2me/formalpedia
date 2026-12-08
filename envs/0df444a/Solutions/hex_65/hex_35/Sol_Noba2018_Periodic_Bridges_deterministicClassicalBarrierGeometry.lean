-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.deterministicClassicalBarrierGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:13:55.61068+00:00
-- url     : https://prove2.me/submissions/9090b00a-b0cc-4ec1-8993-d72f427b11d2

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (w : Ω) (hc : 0 ≤ L.c) (hp : ∀ t : ℝ≥0, L.X t w = L.c * (t : ℝ)) :
    (∀ t : ℝ≥0, runningSup L t w = L.c * (t : ℝ)) ∧
    ∀ x ≥ 0, (∀ t > 0, barrierStrategy L x 0 t w = x + L.c * (t : ℝ)) ∧
      ruinTime L x (barrierStrategy L x 0) w = ⊤ := by
  have H (t : ℝ≥0) : (⨆ s : Icc (0 : ℝ≥0) t, L.X s w) = L.c * (t : ℝ) := by
    let a : Icc (0 : ℝ≥0) t := ⟨t, ⟨t.2, le_refl t⟩⟩
    letI : Nonempty (Icc (0 : ℝ≥0) t) := ⟨a⟩
    have hu (s : Icc (0 : ℝ≥0) t) : L.X s w ≤ L.c * (t : ℝ) := by
      rw [hp]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr s.2.2) hc
    have hB : BddAbove (range (fun s : Icc (0 : ℝ≥0) t => L.X s w)) := by
      refine ⟨L.c * (t : ℝ), ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hu s
    exact (ciSup_le hu).antisymm (le_ciSup_of_le hB a (by simp [a,hp]))
  have hsup (t : ℝ≥0) : runningSup L t w = L.c * (t : ℝ) := by
    unfold runningSup
    rw [← H t]
    congr 1
    funext s
    exact max_eq_left (by rw [hp]; positivity)
  refine ⟨hsup, ?_⟩
  intro x hx
  have hd (t : ℝ≥0) (ht : 0 < t) : barrierStrategy L x 0 t w = x + L.c * (t : ℝ) := by
    unfold barrierStrategy
    rw [if_neg ht.ne', H t, sub_zero]
    exact max_eq_right (add_nonneg hx (mul_nonneg hc t.2))
  refine ⟨hd, ?_⟩
  have hg (t : ℝ≥0) : 0 ≤ riskProcess L x (barrierStrategy L x 0) t w := by
    rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with h | h
    · subst t
      simpa [riskProcess,barrierStrategy,L.X_zero] using hx
    · simp [riskProcess, hd t h, hp t]
  unfold ruinTime
  simp [not_lt.mpr, hg]
