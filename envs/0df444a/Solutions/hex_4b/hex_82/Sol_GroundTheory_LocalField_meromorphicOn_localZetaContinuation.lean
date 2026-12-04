-- Prove2me | solution 1 for GroundTheory.LocalField.meromorphicOn_localZetaContinuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:42:27.548619+00:00
-- url     : https://prove2.me/submissions/cca1e129-ba15-490c-bdba-b6cb4c5f1373

import Mathlib
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
import Definitions.hex_f8.hex_e2.Def_GroundTheory_LocalFields_LocalZetaIntegral
import Theorems.hex_3f.hex_f5.Thm_GroundTheory_LocalField_localZeta_eq_localLFactor_mul
import Theorems.hex_62.hex_89.Thm_GroundTheory_LocalField_differentiable_localZetaRatio
import Theorems.hex_13.hex_af.Thm_GroundTheory_LocalField_meromorphicOn_localLFactor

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
    MeromorphicOn (fun s => localLFactor χ s * localZetaRatio f χ s) Set.univ ∧
      ∀ s : ℂ, -quasiCharExponent χ < s.re →
        localZeta f χ s = localLFactor χ s * localZetaRatio f χ s := by
  refine ⟨fun s hs => ?_, fun s hs => localZeta_eq_localLFactor_mul hf hχ hs⟩
  exact (meromorphicOn_localLFactor χ s hs).mul
    ((differentiable_localZetaRatio hf hχ).analyticAt s).meromorphicAt
end GroundTheory.LocalField
