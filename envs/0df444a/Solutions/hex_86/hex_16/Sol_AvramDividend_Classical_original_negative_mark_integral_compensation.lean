-- Prove2me | solution 1 for AvramDividend.Classical.original_negative_mark_integral_compensation
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:54:10.886315+00:00
-- url     : https://prove2.me/submissions/eb4672f9-4c78-43e4-8fcc-3e8eb2faac7b

import Mathlib
open MeasureTheory Set

theorem solution : ¬ (∀
    (ν : Measure ℝ) (hSupp : ν (Ici (0 : ℝ)) = 0)
    (θ : ℝ) (hθ : 0 < θ)
    (hLarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) ν)
    (hFn : Integrable
      (fun y : ℝ => ∫ t in (0 : ℝ)..(-y), 1 - Real.exp (-θ * t)) ν),
    (∫ y : ℝ,
      Real.exp (θ * y) - 1 -
        θ * y * (Ioo (-1 : ℝ) 1).indicator 1 y ∂ν) =
      θ * ((∫ y in Iic (-1 : ℝ), y ∂ν) +
        (∫ y : ℝ, ∫ t in (0 : ℝ)..(-y),
          1 - Real.exp (-θ * t) ∂ν))) := by
  intro H
  set ν : Measure ℝ := Measure.dirac (-2 : ℝ) with hν
  have hSupp : ν (Ici (0 : ℝ)) = 0 := by
    rw [hν, Measure.dirac_apply' _ measurableSet_Ici]; simp
  have hLarge : IntegrableOn (fun y : ℝ => y) (Iic (-1 : ℝ)) ν := by
    rw [hν, IntegrableOn]
    exact (integrable_const _).congr (ae_eq_dirac _).symm |>.mono_measure Measure.restrict_le_self
  have hFn : Integrable (fun y : ℝ => ∫ t in (0 : ℝ)..(-y), 1 - Real.exp (-1 * t)) ν := by
    rw [hν]
    exact (integrable_const _).congr (ae_eq_dirac _).symm
  have hEq := H ν hSupp 1 one_pos hLarge hFn
  -- left side
  have hL : (∫ y : ℝ, Real.exp (1 * y) - 1 - 1 * y * (Ioo (-1 : ℝ) 1).indicator 1 y ∂ν)
      = Real.exp (-2) - 1 := by
    rw [hν, integral_dirac, Set.indicator_of_notMem (show (-2 : ℝ) ∉ Ioo (-1) 1 by
      simp only [mem_Ioo, not_and, not_lt]; intro h; linarith)]
    ring_nf
  have hM : (∫ y in Iic (-1 : ℝ), y ∂ν) = -2 := by
    rw [hν, restrict_dirac' measurableSet_Iic, if_pos (show (-2 : ℝ) ∈ Iic (-1) by
      simp only [mem_Iic]; norm_num), integral_dirac]
  -- the third term vanishes
  set I : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..(-y), 1 - Real.exp (-1 * t) ∂ν with hI
  have hIc : ∀ y, 2 < y → I y = Real.exp 2 - 1 := by
    intro y hy
    simp only [hI]
    rw [intervalIntegral.integral_of_ge (by linarith), hν, restrict_dirac' measurableSet_Ioc,
      if_pos (show (-2 : ℝ) ∈ Ioc (-y) 0 by constructor <;> linarith), integral_dirac]
    ring_nf
  have hnot : ¬ Integrable I volume := by
    intro hint
    have h1 : IntegrableOn I (Ioi 2) volume := hint.integrableOn
    have h2 : IntegrableOn (fun _ : ℝ => Real.exp 2 - 1) (Ioi 2) volume :=
      h1.congr_fun (fun y hy => hIc y hy) measurableSet_Ioi
    rw [integrableOn_const_iff] at h2
    rcases h2 with h2 | h2
    · have h3 := Real.add_one_lt_exp (x := 2) two_ne_zero
      rw [enorm_eq_zero] at h2
      linarith
    · simp at h2
  have hJ : (∫ y : ℝ, I y) = 0 := integral_undef hnot
  have : (∫ y : ℝ, I y) = ∫ y : ℝ, ∫ t in (0 : ℝ)..(-y), 1 - Real.exp (-1 * t) ∂ν := rfl
  rw [hL, hM, ← this, hJ] at hEq
  have hpos := Real.exp_pos (-2)
  linarith
