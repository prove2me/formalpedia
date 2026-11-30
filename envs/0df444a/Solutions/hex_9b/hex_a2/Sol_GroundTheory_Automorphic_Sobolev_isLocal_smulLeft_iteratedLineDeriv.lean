-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.isLocal_smulLeft_iteratedLineDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:48:16.979491+00:00
-- url     : https://prove2.me/submissions/a6f0b315-7cd9-4097-a597-aef1aa9baa6b

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_b1.hex_62.Thm_GroundTheory_Automorphic_Sobolev_isLocal_iteratedLineDeriv
import Theorems.hex_7b.hex_dd.Thm_GroundTheory_Automorphic_Sobolev_isLocal_smulLeft


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {k : ℕ}
    (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsLocal (smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
      iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) w) :=
  (isLocal_smulLeft χ.hasTemperateGrowth).comp (isLocal_iteratedLineDeriv w)
end GroundTheory.Automorphic.Sobolev
