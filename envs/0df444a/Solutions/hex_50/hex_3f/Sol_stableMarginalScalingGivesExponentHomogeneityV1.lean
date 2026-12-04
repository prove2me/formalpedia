-- Prove2me | solution 1 for stableMarginalScalingGivesExponentHomogeneityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:12:31.651898+00:00
-- url     : https://prove2.me/submissions/bcd401fc-20e4-440c-85f4-2cbcb837b246

import Mathlib
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (α : ℝ) (hα : 0 < α)
    (hXm : ∀ t, Measurable (X t))
    (Ψ : ℝ → ℂ)
    (hLaw : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
        Complex.exp (((t:ℝ):ℂ) * Ψ θ))
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/α)) * X 1 w ∈ B}) :
    ∀ (r θ : ℝ), 0 < r → Ψ (r*θ) = ((r^α:ℝ):ℂ) * Ψ θ := by
  have hMap (t : NNReal) (ht : 0 < t) :
      Measure.map (X t) P = Measure.map (fun w => ((t:ℝ)^(1/α)) * X 1 w) P := by
    ext B hB
    rw [Measure.map_apply (hXm t) hB, Measure.map_apply ((hXm 1).const_mul _) hB]
    exact hStable t ht B hB
  let f (θ y : ℝ) := Complex.exp (Complex.I * (↑(θ * y) : ℂ))
  have hf (θ : ℝ) : Measurable (f θ) := by dsimp [f]; fun_prop
  have hPull (t : NNReal) (ht : 0 < t) (θ : ℝ) :
      (∫ w, f θ (X t w) ∂P) =
      ∫ w, f θ (((t:ℝ)^(1/α)) * X 1 w) ∂P := by
    calc
      _ = ∫ y, f θ y ∂(Measure.map (X t) P) :=
        (integral_map (hXm t).aemeasurable (hf θ).aestronglyMeasurable).symm
      _ = ∫ y, f θ y ∂(Measure.map (fun w => ((t:ℝ)^(1/α)) * X 1 w) P) := by rw [hMap t ht]
      _ = _ := integral_map ((hXm 1).const_mul _).aemeasurable (hf θ).aestronglyMeasurable
  intro r θ hr
  let u : NNReal := (r^α).toNNReal
  have hp : 0 < r^α := Real.rpow_pos_of_pos hr _
  have hu : 0 < u := Real.toNNReal_pos.mpr hp
  have huR : (u:ℝ) = r^α := Real.coe_toNNReal _ hp.le
  have hPow (t : NNReal) : (((u*t : NNReal):ℝ)^(1/α)) = r * ((t:ℝ)^(1/α)) := by
    rw [NNReal.coe_mul,huR,Real.mul_rpow hp.le (NNReal.coe_nonneg _),← Real.rpow_mul hr.le]
    rw [show α * (1/α) = 1 by field_simp [hα.ne'],Real.rpow_one]
  have hExp (t : NNReal) :
      Complex.exp (((t:ℝ):ℂ) * Ψ (r*θ)) =
      Complex.exp (((t:ℝ):ℂ) * (((r^α:ℝ):ℂ) * Ψ θ)) := by
    by_cases ht : t=0
    · simp [ht]
    have ht' : 0 < t := bot_lt_iff_ne_bot.mpr ht
    have he : (∫ w, f (r*θ) (X t w) ∂P) = ∫ w, f θ (X (u*t) w) ∂P := by
      rw [hPull t ht' (r*θ),hPull (u*t) (mul_pos hu ht') θ,hPow]
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp [f]
      congr 3
      ring
    change (∫ w, Complex.exp (Complex.I * (↑((r*θ) * X t w) : ℂ)) ∂P) =
      ∫ w, Complex.exp (Complex.I * (↑(θ * X (u*t) w) : ℂ)) ∂P at he
    rw [hLaw,hLaw,NNReal.coe_mul,huR,Complex.ofReal_mul] at he
    rw [he]
    congr 1
    ring
  apply neg_injective
  apply complexExponentialSemigroupParameterUniqueV1
  intro t ht
  simpa only [neg_mul_neg, Real.coe_toNNReal _ ht] using hExp t.toNNReal
