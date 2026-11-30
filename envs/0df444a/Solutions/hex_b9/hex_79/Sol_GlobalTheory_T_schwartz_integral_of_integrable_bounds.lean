-- Prove2me | solution 1 for GlobalTheory.T.schwartz_integral_of_integrable_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:51.313359+00:00
-- url     : https://prove2.me/submissions/e8169987-031d-4634-b59a-0b769f5bd8c3

import Mathlib
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBounds
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBoundsStatement
import Theorems.hex_a4.hex_9c.Thm_GlobalTheory_ConeSch_exists_schwartz_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace S] (ν : Measure S)
    (f : S → SchwartzMap D ℂ),
    (∀ (n : ℕ) (x : D), AEStronglyMeasurable (fun s => iteratedFDeriv ℝ n (f s) x) ν) →
    (∀ m n : ℕ, ∃ c : S → ℝ, Integrable c ν ∧ ∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
    ∃ G : SchwartzMap D ℂ, (∀ x, G x = ∫ s, f s x ∂ν) ∧
      (∀ (n : ℕ) (x : D), iteratedFDeriv ℝ n G x = ∫ s, iteratedFDeriv ℝ n (f s) x ∂ν) ∧
      ∀ (m n : ℕ) (c : S → ℝ), Integrable c ν → (∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
        SchwartzMap.seminorm ℂ m n G ≤ ∫ s, c s ∂ν := by
  first | exact @GlobalTheory.ConeSch.exists_schwartz_integral | exact GlobalTheory.ConeSch.exists_schwartz_integral | (intros; apply GlobalTheory.ConeSch.exists_schwartz_integral <;> assumption)
end _root_.GlobalTheory.T
