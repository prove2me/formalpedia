-- Prove2me | solution 1 for GlobalTheory.DensitySplit.algebraMap_int_ratIntegers_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:37.086079+00:00
-- url     : https://prove2.me/submissions/f38b602f-c0b0-4675-8c30-84de1c1d5c89

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.DensitySplit
open Filter Topology Set GroundTheory.Global
namespace GlobalTheory.DensitySplit
theorem _root_.solution : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
  intro x
  refine ⟨Rat.ringOfIntegersEquiv x, ?_⟩
  have : algebraMap ℤ (𝓞 ℚ) = (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) := RingHom.ext_int _ _
  rw [this]
  exact Rat.ringOfIntegersEquiv.symm_apply_apply x
end GlobalTheory.DensitySplit
