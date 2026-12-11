-- Prove2me | solution 1 for Mata2024.Bridges.variableUpperStieltjesPairUnique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:48:44.969106+00:00
-- url     : https://prove2.me/submissions/1b82ba66-df5e-4202-9ed8-b4e0291f5bad

import Theorems.hex_37.hex_9c.Thm_Mata2024_Bridges_variableUpperWorkloadComparison
import Theorems.hex_e7.hex_97.Thm_Noba2021_Bridges_singularMeasurePairUniqueness
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

private theorem eq_of_measure_of_zero (A B : StieltjesFunction ℝ)
    (hA : ∀ t < 0, A t = 0) (hB : ∀ t < 0, B t = 0)
    (h : A.measure = B.measure) : A = B := by
  ext t
  have hat (U : StieltjesFunction ℝ) (hu : ∀ t < 0, U t = 0) :
      Tendsto U atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    exact (hu x hx).symm
  have hp (U : StieltjesFunction ℝ) (hu : ∀ t < 0, U t = 0) : 0 ≤ U t := by
    let s := min (t-1) (-1)
    have hs : s < 0 := (min_le_right (t-1) (-1)).trans_lt (by norm_num)
    have hst : s ≤ t := (min_le_left (t-1) (-1)).trans (by linarith)
    exact hu s hs ▸ U.mono hst
  have hh := congrArg (fun μ : Measure ℝ => μ (Iic t)) h
  rw [A.measure_Iic (hat A hA),B.measure_Iic (hat B hB),sub_zero,sub_zero] at hh
  exact (ENNReal.ofReal_eq_ofReal_iff (hp A hA) (hp B hB)).mp hh

theorem solution (y a : ℝ → ℝ) (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (hl₁ : ∀ t < 0, L₁ t = 0) (hr₁ : ∀ t < 0, R₁ t = 0)
    (hl₂ : ∀ t < 0, L₂ t = 0) (hr₂ : ∀ t < 0, R₂ t = 0)
    (h1 : ∀ t, y t - L₁ t + R₁ t ∈ Icc 0 (a t))
    (h2 : ∀ t, y t - L₂ t + R₂ t ∈ Icc 0 (a t))
    (hcL₁ : L₁.measure {t | y t - L₁ t + R₁ t < a t} = 0)
    (hcR₁ : R₁.measure {t | 0 < y t - L₁ t + R₁ t} = 0)
    (hcL₂ : L₂.measure {t | y t - L₂ t + R₂ t < a t} = 0)
    (hcR₂ : R₂.measure {t | 0 < y t - L₂ t + R₂ t} = 0)
    (hm₁ : L₁.measure ⟂ₘ R₁.measure) (hm₂ : L₂.measure ⟂ₘ R₂.measure) :
    L₁ = L₂ ∧ R₁ = R₂ := by
  have e : L₁ + R₂ = L₂ + R₁ := by
    ext t
    change L₁ t + R₂ t = L₂ t + R₁ t
    by_cases ht : (-1:ℝ) ≤ t
    · have hp : (-1:ℝ) < 0 := by norm_num
      have hA := Mata2024.Bridges.variableUpperWorkloadComparison y a (-1) L₁ R₁ L₂ R₂
        (by simp [hl₁ _ hp,hr₁ _ hp,hl₂ _ hp,hr₂ _ hp]) h1 h2 hcR₁ hcL₂ t ht
      have hB := Mata2024.Bridges.variableUpperWorkloadComparison y a (-1) L₂ R₂ L₁ R₁
        (by simp [hl₁ _ hp,hr₁ _ hp,hl₂ _ hp,hr₂ _ hp]) h2 h1 hcR₂ hcL₁ t ht
      linarith
    · have h : t < 0 := (lt_of_not_ge ht).trans (by norm_num)
      simp [hl₁ t h,hr₁ t h,hl₂ t h,hr₂ t h]
  have hm : L₁.measure + R₂.measure = L₂.measure + R₁.measure := by
    calc
      _ = (L₁ + R₂).measure := (StieltjesFunction.measure_add L₁ R₂).symm
      _ = (L₂ + R₁).measure := by rw [e]
      _ = _ := StieltjesFunction.measure_add L₂ R₁
  obtain ⟨hl,hr⟩ :=
    Noba2021.Bridges.singularMeasurePairUniqueness L₁.measure R₁.measure L₂.measure R₂.measure hm hm₁ hm₂
  exact ⟨eq_of_measure_of_zero L₁ L₂ hl₁ hl₂ hl,eq_of_measure_of_zero R₁ R₂ hr₁ hr₂ hr⟩
