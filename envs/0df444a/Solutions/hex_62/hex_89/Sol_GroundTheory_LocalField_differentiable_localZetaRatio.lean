-- Prove2me | solution 1 for GroundTheory.LocalField.differentiable_localZetaRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:54.660875+00:00
-- url     : https://prove2.me/submissions/81bb0eb7-8073-43f1-a2b8-b9949e133c50

import Mathlib
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
import Definitions.hex_f8.hex_e2.Def_GroundTheory_LocalFields_LocalZetaIntegral
import Theorems.hex_8b.hex_11.Thm_GroundTheory_LocalField_differentiable_evalQpow
import Theorems.hex_85.hex_02.Thm_GroundTheory_LocalField_exists_localZetaRatio_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
variable {f : K → ℂ} {χ : Kˣ →* ℂˣ}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : f ∈ schwartzBruhat K) (hχ : Continuous χ) :
    Differentiable ℂ (localZetaRatio f χ) := by
  obtain ⟨P, hP, -⟩ := exists_localZetaRatio_eq hf hχ
  have : localZetaRatio f χ = evalQpow K P := funext hP
  rw [this]
  exact differentiable_evalQpow P
end GroundTheory.LocalField
