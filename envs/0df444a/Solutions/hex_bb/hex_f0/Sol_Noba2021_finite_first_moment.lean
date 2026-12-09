-- Prove2me | solution 1 for Noba2021.finite_first_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:09:26.688184+00:00
-- url     : https://prove2.me/submissions/b1ff82fd-bec3-4444-8bd3-c8604e543039

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_ab.hex_82.Thm_Noba2021_Bridges_largeJumpMomentImpliesUnitMoment
import Theorems.hex_19.hex_32.Thm_Noba2021_Bridges_actualBoundedVariation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) :
    (Integrable (M.X 1) P ↔ (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) < ⊤) ∧
      (BV M ↔ ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t => M.X t ω) univ) := by
  exact ⟨⟨Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F M,
      Noba2021.Bridges.largeJumpMomentImpliesUnitMoment P F M⟩,
    Noba2021.Bridges.actualBoundedVariation P F M⟩
