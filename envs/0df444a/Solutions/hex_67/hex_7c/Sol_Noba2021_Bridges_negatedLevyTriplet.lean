-- Prove2me | solution 1 for Noba2021.Bridges.negatedLevyTriplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:50.982368+00:00
-- url     : https://prove2.me/submissions/4848e8ae-fb56-4039-b2bb-d9b06a5af100

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (b : ℝ) (σ : ℝ≥0) (ν : Measure ℝ)
    (hX : IsLevyKhintchineTriplet P X b σ ν) :
    IsLevyKhintchineTriplet P (fun t ω => -X t ω) (-b) σ
      (ν.map (fun z : ℝ => -z)) := by
  let N (z : ℝ) := -z
  let G (θ z : ℝ) := Complex.exp (Complex.I*((θ*z:ℝ):ℂ))-1 -
    (if |z| < 1 then Complex.I*((θ*z:ℝ):ℂ) else 0)
  have hN : Measurable N := measurable_neg
  have he (θ z : ℝ) : G θ (N z) = G (-θ) z := by simp [G,N,mul_neg,neg_mul]
  have hG (θ : ℝ) : Measurable (G θ) := by
    unfold G
    have hm : Measurable (fun z : ℝ => Complex.exp (Complex.I*((θ*z:ℝ):ℂ))-1) := by fun_prop
    apply hm.sub
    exact Measurable.ite (measurableSet_lt measurable_abs measurable_const)
      (by fun_prop) measurable_const
  refine ⟨?_,?_,?_,?_⟩
  · rw [Measure.map_apply hN (measurableSet_singleton _),show N ⁻¹' ({0}:Set ℝ) = {0} from by
      ext z; simp [N]]
    exact hX.1
  · have hm : Measurable (fun z : ℝ => ENNReal.ofReal (min 1 (z^2))) := by fun_prop
    rw [lintegral_map hm hN]
    simpa only [N,neg_sq] using hX.2.1
  · intro θ
    change Integrable (G θ) (ν.map N)
    apply (integrable_map_measure (hG θ).aestronglyMeasurable hN.aemeasurable).mpr
    exact (hX.2.2.1 (-θ)).congr (Eventually.of_forall (fun z => (he θ z).symm))
  · intro t θ
    have h := hX.2.2.2 t (-θ)
    have hg : (∫ z, G θ z ∂ν.map N) = ∫ z, G (-θ) z ∂ν := by
      rw [integral_map hN.aemeasurable (hG θ).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall (he θ))
    simp only [mul_neg,neg_mul,neg_sq] at h ⊢
    convert h using 3 <;> aesop
