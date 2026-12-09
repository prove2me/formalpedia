-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.negativeInitialBarrierOfValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:09:04.595193+00:00
-- url     : https://prove2.me/submissions/66ee90c9-2150-4432-bec6-2facd75c55a3

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The negative-initial-reserve part of the actual barrier cash identity
follows directly from the negative half-line exponential branch. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ)
    (W : ℝ → ℝ)
    (hZ : ∀ x ≤ 0, parisianScale L p q W x = Real.exp (phi L (p+q)*x))
    (hV : ∀ b ≥ 0, ∀ x : ℝ,
      actualBarrierValue L p q b x = ENNReal.ofReal (barrierProfile L p q W b x)) :
    ∀ b ≥ 0, ∀ x < 0, actualBarrierValue L p q b x =
      ENNReal.ofReal (Real.exp (phi L (p+q)*x))*actualBarrierValue L p q b 0 := by
  intro b hb x hx
  rw [hV b hb x,hV b hb 0]
  have hx' : x ≤ b := hx.le.trans hb
  simp only [barrierProfile,if_pos hx',if_pos hb,hZ x hx.le,hZ 0 le_rfl,mul_zero,Real.exp_zero]
  rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),div_eq_mul_inv,div_eq_mul_inv,one_mul]
