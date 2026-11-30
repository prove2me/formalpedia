-- Prove2me | solution 1 for GlobalTheory.Mom.InPP.gap_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:22:21.084442+00:00
-- url     : https://prove2.me/submissions/5b77ceb1-46b3-475b-b013-4b812fc92a86

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Theorems.hex_67.hex_d0.Thm_GlobalTheory_Mom_IsRange_le_gap
import Theorems.hex_18.hex_8f.Thm_GlobalTheory_Mom_abs_add_abs_le_dist1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
namespace GlobalTheory.Mom
namespace InPP
theorem _root_.solution {lam μ : Fin (2 * r + k + 1) → ℝ} {bv c h q : ℝ} (hμ : InPP lam q μ) (S : IsShape k r lam bv)
    (H : IsRange k r lam c h q) {a b : Fin (2 * r + k + 1)} (hab : a < b) :
    99 / 100 * (lam a - lam b) ≤ μ a - μ b := by
  have h1 := H.le_gap S hab
  have h2 := (abs_add_abs_le_dist1 μ lam hab.ne).trans hμ.2
  have h3 := neg_abs_le (μ a - lam a)
  have h4 := le_abs_self (μ b - lam b)
  linarith
end InPP
end GlobalTheory.Mom
