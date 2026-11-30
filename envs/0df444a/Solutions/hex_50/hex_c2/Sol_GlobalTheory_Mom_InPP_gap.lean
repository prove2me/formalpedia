-- Prove2me | solution 1 for GlobalTheory.Mom.InPP.gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:45.38709+00:00
-- url     : https://prove2.me/submissions/a36730f4-f051-472c-b885-837ee33f8351

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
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
variable {k r : ℕ}
attribute [instance] Flag.nG Flag.iP
namespace GlobalTheory.Mom
namespace InPP
theorem _root_.solution {n : ℕ} {lam μ : Fin n → ℝ} {t : ℝ} (h : InPP lam t μ) {a b : Fin n} (hab : a ≠ b) :
    lam a - lam b - t ≤ μ a - μ b := by
  have h1 := abs_add_abs_le_dist1 μ lam hab
  linarith [h.2, neg_abs_le (μ a - lam a), le_abs_self (μ b - lam b)]
end InPP
end GlobalTheory.Mom
