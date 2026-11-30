-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.integrable_smul_of_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:59:28.894079+00:00
-- url     : https://prove2.me/submissions/e4e7b795-e3e1-4f88-bb89-0c0c0a5718a8

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_3a.hex_bb.Thm_GroundTheory_Automorphic_Sobolev_continuous_smul_of_tsupport_subset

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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {g : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hg : ContinuousOn g Ω) {φ : 𝓢(E, ℂ)} (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Integrable (fun y ↦ φ y • g y) :=
  (continuous_smul_of_tsupport_subset hΩ hg φ.continuous hφΩ).integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hφc.isCompact (isClosed_tsupport _)
      (tsupport_smul_subset_left (φ : E → ℂ) g))
end GroundTheory.Automorphic.Sobolev
