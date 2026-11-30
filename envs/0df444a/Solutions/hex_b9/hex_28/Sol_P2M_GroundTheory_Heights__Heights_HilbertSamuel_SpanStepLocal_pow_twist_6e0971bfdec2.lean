-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepLocal_pow_twist_6e0971bfdec2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:31:32.984231+00:00
-- url     : https://prove2.me/submissions/f1c9217d-afe7-4cf1-a7c4-bcbfb6fa1dae

import Mathlib
import Definitions.hex_76.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepLocal
import Definitions.hex_a9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelLatticeFinite
import Definitions.hex_40.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSpanStepLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepLocal
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepLocal
theorem _root_.solution {K : Type*} [Fintype K] {ι : K → Type*} {Ω : Type*} [Field Ω] (y : (Σ k, ι k) → Ω)
    (a : K → ℤ) (c : ∀ k, ι k) (g w : Ω) (n : ℕ) :
    g * w ^ n * ∏ k, y ⟨k, c k⟩ ^ (-((n : ℤ) * a k)) = g * (w * ∏ k, y ⟨k, c k⟩ ^ (-a k)) ^ n := by
  rw [mul_pow, ← Finset.prod_pow, mul_assoc]
  congr 3; funext k
  rw [← zpow_natCast, ← zpow_mul]; ring_nf
end GroundTheory.Heights₂.Heights.HilbertSamuel.SpanStepLocal
