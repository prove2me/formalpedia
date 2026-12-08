-- Prove2me | solution 1 for Noba2018.Periodic.zeroBarrierCriterionOfOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:27.612314+00:00
-- url     : https://prove2.me/submissions/911ea282-1de4-4ca8-802b-d74248bb45b0

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ)
    (hsel : candidate L q r W = 0 ↔ ¬ hPositiveAtZero L q r W)
    (hWbv : L.BoundedVariation → W 0 = 1/L.drift)
    (hWubv : ¬ L.BoundedVariation → W 0 = 0)
    (hG : 0 < L.σ → derivZeroPlus W = ((2/L.σ^2 : ℝ) : EReal))
    (hI : L.σ = 0 → L.ν (Iio (0 : ℝ)) = ⊤ → derivZeroPlus W = ⊤)
    (hF : L.σ = 0 → L.ν (Iio (0 : ℝ)) < ⊤ →
      derivZeroPlus W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal)) :
    candidate L q r W = 0 ↔
      (0 < L.σ ∧ r ≤ L.σ^2/2*phi L (q+r)^2) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) < ⊤ ∧
        phi L (q+r)^2 ≥ r*((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2+
          phi L (q+r)/L.drift)) := by
  let θ := phi L (q+r)
  by_cases hσ : 0 < L.σ
  · have hbv : ¬ L.BoundedVariation := fun h => hσ.ne' h.1
    have hs2 : 0 < L.σ^2 := sq_pos_of_pos hσ
    rw [hsel, hPositiveAtZero, hG hσ, hWubv hbv, mul_zero, sub_zero,
      not_lt, EReal.coe_le_coe_iff]
    simp only [hσ, true_and, hσ.ne', false_and, or_false]
    rw [div_le_div_iff₀ hs2 hr]
    constructor <;> intro H <;> nlinarith
  · have hs : L.σ = 0 := le_antisymm (le_of_not_gt hσ) L.σ_nonneg
    by_cases hfinite : L.ν (Iio (0 : ℝ)) < ⊤
    · have hJ : ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂L.ν < ⊤ := by
        calc
          _ ≤ ∫⁻ y in Ioo (-1 : ℝ) 0, (1:ENNReal) ∂L.ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Ioo] with y hy
            rw [← ENNReal.ofReal_one, abs_of_nonpos hy.2.le]
            exact ENNReal.ofReal_le_ofReal (by linarith [hy.1])
          _ = L.ν (Ioo (-1 : ℝ) 0) := by simp
          _ ≤ L.ν (Iio (0 : ℝ)) := measure_mono fun _ hy => hy.2
          _ < ⊤ := hfinite
      have hbv : L.BoundedVariation := ⟨hs,hJ⟩
      rw [hsel, hPositiveAtZero, hF hs hfinite, hWbv hbv,
        not_lt, EReal.coe_le_coe_iff]
      simp only [hσ, false_and, false_or, hs, true_and, hfinite]
      constructor
      · intro H
        have HH : (q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2+θ/L.drift ≤ θ^2/r := by
          linarith only [H, show θ*(1/L.drift) = θ/L.drift by ring]
        simpa [mul_comm] using (le_div_iff₀ hr).mp HH
      · intro H
        have HH := (le_div_iff₀ hr).mpr (show
          ((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2+θ/L.drift)*r ≤ θ^2
          from by simpa [mul_comm] using H)
        linarith only [HH, show θ*(1/L.drift) = θ/L.drift by ring]
    · have htop : L.ν (Iio (0 : ℝ)) = ⊤ := top_le_iff.mp (le_of_not_gt hfinite)
      rw [hsel, hPositiveAtZero, hI hs htop]
      have hLt : (((phi L (q+r)^2/r-phi L (q+r)*W 0 : ℝ) : EReal)) < ⊤ :=
        EReal.coe_lt_top _
      constructor
      · intro hh
        exact (hh hLt).elim
      · rintro (⟨hpos,_⟩ | ⟨_,hfin,_⟩)
        · exact (hσ hpos).elim
        · exact (hfinite hfin).elim

