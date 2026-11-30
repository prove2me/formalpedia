-- Prove2me | solution 1 for GlobalTheory.Mom.IsRange.radius_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:54:05.103145+00:00
-- url     : https://prove2.me/submissions/f4e75b2c-a0d3-4072-875c-0d3762492b1e

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode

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
variable {c Ch Cg C₀ bv h q : ℝ} {P : Mat k r} {lam μ : Fin (2 * r + k + 1) → ℝ}
  {R : (Fin (2 * r + k + 1) → ℝ) → HRep k r}
namespace GlobalTheory.Mom
namespace IsRange
theorem _root_.solution (hr : IsRange k r lam c h q) (hq : 0 ≤ q) : 100 * q ≤ h := by
  obtain ⟨hc, -, h0, -⟩ := hr
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 * r + 2) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have h2 : c * (100 * q) ≤ 100 * max 1 c * q := by nlinarith [le_max_right 1 c]
  have h3 : 0 ≤ 100 * max 1 c * q := le_trans (by positivity) h2
  refine le_of_mul_le_mul_left ?_ hc
  nlinarith
end IsRange
end GlobalTheory.Mom
