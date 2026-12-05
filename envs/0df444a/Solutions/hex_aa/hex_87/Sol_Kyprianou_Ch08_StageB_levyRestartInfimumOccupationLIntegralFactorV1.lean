-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.levyRestartInfimumOccupationLIntegralFactorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:37:11.807745+00:00
-- url     : https://prove2.me/submissions/3e36cb22-7448-407f-a67b-8cc29e78f55a

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_ef.hex_f7.Thm_Kyprianou_Ch08_StageB_levyRestartInfimumReflectedOccupationRewardV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hXm : ∀ t, Measurable (X t)) (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ)
    (H : Ω → ℝ) (hH : Measurable[hτ.measurableSpace] H)
    (hHB : ∀ ω, 0 ≤ H ω ∧ H ω ≤ 1) (hHz : ∀ ω, τ ω = ⊤ → H ω = 0)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (x : ℝ) (hx : 0 ≤ x)
    (A : Set ℝ) (hA : MeasurableSet A) :
    let r (ω : Ω) := (τ ω).untopD 0
    let L (ω : Ω) := ν {t | reflectAtInf (fun u w => X (r ω + u) w - X (r ω) w) x t ω ∈ A}
    let Q (ω : Ω) := ν {t | reflectAtInf X x t ω ∈ A}
    (∫⁻ ω, ENNReal.ofReal (H ω) * L ω ∂P) =
      ENNReal.ofReal (∫ ω, H ω ∂P) * ∫⁻ ω, Q ω ∂P := by
  let r (ω : Ω) := (τ ω).untopD 0
  let L (ω : Ω) := ν {t | reflectAtInf (fun u w => X (r ω + u) w - X (r ω) w) x t ω ∈ A}
  let Q (ω : Ω) := ν {t | reflectAtInf X x t ω ∈ A}
  have h := levyRestartInfimumReflectedOccupationRewardV1 P F X hX hF hXm τ hτ H hH hHB hHz
    ν x hx A hA
  change Integrable (fun ω => H ω * (L ω).toReal) P ∧
    Integrable (fun ω => (Q ω).toReal) P ∧
      (∫ ω, H ω * (L ω).toReal ∂P) = (∫ ω, H ω ∂P) * (∫ ω, (Q ω).toReal ∂P) at h
  have hL (ω : Ω) : ENNReal.ofReal (H ω * (L ω).toReal) = ENNReal.ofReal (H ω) * L ω := by
    rw [ENNReal.ofReal_mul (hHB ω).1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hQ (ω : Ω) : ENNReal.ofReal (Q ω).toReal = Q ω :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hI := ofReal_integral_eq_lintegral_ofReal h.1
    (Eventually.of_forall (fun ω => mul_nonneg (hHB ω).1 ENNReal.toReal_nonneg))
  have hJ := ofReal_integral_eq_lintegral_ofReal h.2.1
    (Eventually.of_forall (fun ω => ENNReal.toReal_nonneg (a := Q ω)))
  simp_rw [hL] at hI
  simp_rw [hQ] at hJ
  have h0 : 0 ≤ ∫ ω, H ω ∂P := integral_nonneg (fun ω => (hHB ω).1)
  change (∫⁻ ω, ENNReal.ofReal (H ω) * L ω ∂P) =
    ENNReal.ofReal (∫ ω, H ω ∂P) * ∫⁻ ω, Q ω ∂P
  rw [← hI, h.2.2, ENNReal.ofReal_mul h0, hJ]
