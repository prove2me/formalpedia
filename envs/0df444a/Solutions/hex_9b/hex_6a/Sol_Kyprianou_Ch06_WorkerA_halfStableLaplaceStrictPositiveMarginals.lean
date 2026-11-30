-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.halfStableLaplaceStrictPositiveMarginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:08:51.299126+00:00
-- url     : https://prove2.me/submissions/0dba354d-147b-4cbf-a56c-2f4383094ab8

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The half-stable Laplace transform forces strictly positive marginals at positive times. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hLap : ∀ (t : NNReal) (q : Real), 0 ≤ q →
      Integrable (fun w => Real.exp (-q * X t w)) P ∧
      (∫ w, Real.exp (-q * X t w) ∂P) =
        Real.exp (-(t : Real) * (q ^ (1/2 : Real)))) :
    ∀ t : NNReal, 0 < t → ∀ᵐ w ∂P, 0 < X t w := by
  intro t ht
  let A : Set Omega := {w | X t w ≤ 0}
  have htR : 0 < (t : Real) := NNReal.coe_pos.mpr ht
  have hbound (n : Nat) : P A ≤ ENNReal.ofReal (Real.exp (-(t : Real)*(n : Real))) := by
    let q : Real := (n : Real)^2
    have hq : 0 ≤ q := sq_nonneg _
    obtain ⟨hi,he⟩ := hLap t q hq
    have h := hi.measure_le_integral
      (Eventually.of_forall fun w => (Real.exp_pos _).le) (s := A)
      (fun w hw => Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hq) hw))
    have hr : q ^ (1/2 : Real) = (n : Real) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_sq (Nat.cast_nonneg n)
    rwa [he,hr] at h
  have hlimitR : Tendsto (fun n : Nat => Real.exp (-(t : Real)*(n : Real)))
      atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [Function.comp_def,neg_mul] using
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop htR))
  have hlimit : Tendsto (fun n : Nat => ENNReal.ofReal (Real.exp (-(t : Real)*(n : Real))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlimitR
  have hz : P A = 0 := le_antisymm (ge_of_tendsto' hlimit hbound) bot_le
  rw [ae_iff]
  simpa only [not_lt] using hz
