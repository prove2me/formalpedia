-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.four_le_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:54:32.751155+00:00
-- url     : https://prove2.me/submissions/998d3e34-8a02-4ee8-8654-30489a663212

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_50.hex_c2.Thm_GlobalTheory_Mom_InPP_gap
import Theorems.hex_98.hex_ef.Thm_GlobalTheory_Mom_Standing_radius_le_gap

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
open GlobalTheory.Mom.Standing
namespace GlobalTheory.Mom.Standing
theorem _root_.solution (H : Standing k r c Ch Cg C₀ P lam bv h q R) (hμ : InPP lam (q + r + 2) μ)
    {i j : Fin (2 * r + k + 1)} (hij : i < j) : 4 ≤ μ i - μ j := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (2 * r + 2 : ℝ) ^ 3 ≤ Cg * (2 * r + 2 : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) H.2.2.2.1
  have h2 : 8 * (r : ℝ) + 8 ≤ (2 * r + 2 : ℝ) ^ 3 := by nlinarith [mul_nonneg hr hr, mul_nonneg hr (mul_nonneg hr hr)]
  linarith [hμ.gap hij.ne, H.radius_le_gap hij, H.2.2.2.2.2.2.2.1 i j hij]
end GlobalTheory.Mom.Standing
