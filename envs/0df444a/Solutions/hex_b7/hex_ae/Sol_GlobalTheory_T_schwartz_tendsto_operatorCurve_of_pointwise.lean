-- Prove2me | solution 1 for GlobalTheory.T.schwartz_tendsto_operatorCurve_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:07:27.14664+00:00
-- url     : https://prove2.me/submissions/c8bc898c-bfb1-4520-a2c3-07ddb3f103ee

import Mathlib
import Definitions.hex_c7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzTendstoOperatorCurveOfPointwise
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_41.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzTendstoOperatorCurveOfPointwiseStatement
import Theorems.hex_c7.hex_30.Thm_GlobalTheory_schwartz_tendsto_apply_of_tendsto_pointwise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : ℝ → SchwartzMap V ℂ →L[ℂ] SchwartzMap V ℂ),
    (∀ f, Filter.Tendsto (fun t => S t f) (nhdsWithin 0 {0}ᶜ) (nhds f)) →
    ∀ (g : ℝ → SchwartzMap V ℂ) (g₀ : SchwartzMap V ℂ), Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds g₀) →
      Filter.Tendsto (fun t => S t (g t)) (nhdsWithin 0 {0}ᶜ) (nhds g₀) := by
  first | exact @GlobalTheory.schwartz_tendsto_apply_of_tendsto_pointwise | exact GlobalTheory.schwartz_tendsto_apply_of_tendsto_pointwise | (intros; apply GlobalTheory.schwartz_tendsto_apply_of_tendsto_pointwise <;> assumption)
end _root_.GlobalTheory.T
