-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gou_transform_completion_from_positive_discounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:35:36.544055+00:00
-- url     : https://prove2.me/submissions/43efca7e-a702-4db1-b4d6-d6f4117a1402

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Theorems.hex_2c.hex_25.Thm_Kyprianou_Ch08_StageB_gou_zero_H_boundary_from_integrability
import Theorems.hex_56.hex_68.Thm_Kyprianou_Ch08_StageB_discountedClock_right_limit_zero

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : GOUInput Ω P)
    (ψ : ℝ → ℝ) (y a : ℝ) (hr : 0 < M.meanReversion)
    (hLoc : ∀ u : ℝ, 0 < u → IntervalIntegrable (fun v => ψ v / v) volume 0 u)
    (hT : AEMeasurable (fun w => (GOUExit M y a w : ℝ≥0∞)) P)
    (hPositive : ∀ θ : ℝ, 0 < θ →
      IsGOUPositiveHDomain ψ M.meanReversion θ y a ∧
        (∫ w, discountedAt θ (GOUExit M y a w) ∂P) =
          GOUPositiveHRatio ψ M.meanReversion θ y a) :
    IsGOUTheorem812TransformConclusion M ψ y a := by
  let r := M.meanReversion
  have hd : r / r = 1 := div_self (show r ≠ 0 from hr.ne')
  have hD := (hPositive r hr).1
  have hY : HIsIntegrable ψ r 1 y := by
    have h := hD.2.2.1
    change HIsIntegrable ψ r (r/r) y at h
    rw [hd] at h
    exact h
  have hA : HIsIntegrable ψ r 1 a := by
    have h := hD.2.2.2.1
    change HIsIntegrable ψ r (r/r) a at h
    rw [hd] at h
    exact h
  have hB := Kyprianou.Ch08.StageB.gou_zero_H_boundary_from_integrability
    ψ r y a 1 hr hLoc hY hA
  have hq : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  have hQ : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ),
      GOUPositiveHRatio ψ r θ y a = ∫ w, discountedAt θ (GOUExit M y a w) ∂P :=
    hq.mono (fun θ hθ => (hPositive θ hθ).2.symm)
  have hP := hB.2.congr' hQ
  have hClock := Kyprianou.Ch08.StageB.discountedClock_right_limit_zero
    P (fun w => (GOUExit M y a w : ℝ≥0∞)) hT
  have hf : (1 : ℝ) = ∫ w, discountedAt 0 (GOUExit M y a w) ∂P :=
    tendsto_nhds_unique hP hClock
  exact ⟨hPositive, hf ▸ hB⟩
