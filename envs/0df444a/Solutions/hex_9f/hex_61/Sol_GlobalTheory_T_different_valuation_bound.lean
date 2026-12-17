-- Prove2me | solution 1 for GlobalTheory.T.different_valuation_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:43:05.550545+00:00
-- url     : https://prove2.me/submissions/8025d01c-fdf2-4925-92ca-072c51dfc293

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBound
import Mathlib
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_4b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuation
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Theorems.hex_68.hex_e8.Thm_GlobalTheory_AbsDifferent_abs_traceDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (K : Type) [Field K] (w : AbsoluteValue K ℝ),
    IsNonarchimedean w → ∀ p : ℕ, p.Prime → w (p : K) < 1 → ∀ φ : E →+* K,
    (∀ k, w (φ ((integralBasis E).traceDual k)) ≤ w (p : K) ^ (-GlobalTheory.ShFam.Pad.vDiff E p)) ∧
      ∃ k, w (φ ((integralBasis E).traceDual k)) = w (p : K) ^ (-GlobalTheory.ShFam.Pad.vDiff E p) := by
  first | exact @GlobalTheory.AbsDifferent.abs_traceDual | exact GlobalTheory.AbsDifferent.abs_traceDual | (intros; apply GlobalTheory.AbsDifferent.abs_traceDual <;> assumption)
end _root_.GlobalTheory.T
