-- Prove2me | solution 1 for Formalism.L2.Th1.E.unitAtAlt.disc_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:11.250134+00:00
-- url     : https://prove2.me/submissions/050ef06e-70b1-4657-bd71-9b9e5a7e7678

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.unitAtAlt
variable {K : Type} [Field K] (W : WeierstrassCurve K)
set_option maxHeartbeats 800000
namespace Formalism.L2.Th1.E.unitAtAlt
theorem _root_.solution (x y : K) (h : W.toAffine.Equation x y) :
    W.Δ =
      (2 * y + W.a₁ * x + W.a₃) *
        (-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 2 *
            (-W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
              (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃)) -
          8 * W.a₁ * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
              W.a₁ * (2 * y + W.a₁ * x + W.a₃)) ^ 2 -
          27 * (2 * y + W.a₁ * x + W.a₃) ^ 3 +
          9 * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) *
            (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) + W.a₁ * (2 * y + W.a₁ * x + W.a₃)) *
            (2 * y + W.a₁ * x + W.a₃)) +
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
        ((W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) -
          16 * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
              W.a₁ * (2 * y + W.a₁ * x + W.a₃)) ^ 2) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  first
  | linear_combination (432 * (W.a₆ + (y ^ 2 + W.a₁ * x * y + W.a₃ * y - x ^ 3 - W.a₂ * x ^ 2 - W.a₄ * x)) + (W.a₁ ^ 2 + 4 * W.a₂) ^ 3 + 216 * W.a₃ ^ 2 - 36 * (W.a₁ ^ 2 + 4 * W.a₂) * (2 * W.a₄ + W.a₁ * W.a₃)) * h
  | linear_combination (-(432 * (W.a₆ + (y ^ 2 + W.a₁ * x * y + W.a₃ * y - x ^ 3 - W.a₂ * x ^ 2 - W.a₄ * x)) + (W.a₁ ^ 2 + 4 * W.a₂) ^ 3 + 216 * W.a₃ ^ 2 - 36 * (W.a₁ ^ 2 + 4 * W.a₂) * (2 * W.a₄ + W.a₁ * W.a₃))) * h
end Formalism.L2.Th1.E.unitAtAlt
