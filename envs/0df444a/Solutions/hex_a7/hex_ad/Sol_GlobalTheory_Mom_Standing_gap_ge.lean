-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.gap_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:20.430103+00:00
-- url     : https://prove2.me/submissions/a423f6fc-3407-4363-a6ca-2c68f210b51e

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
theorem _root_.solution (H : Standing k r c Ch Cg C₀ P lam bv h q R) (hμ : InPP lam q μ) {i j : Fin (2 * r + k + 1)}
    (hij : i < j) : 0.98 * (lam i - lam j) ≤ μ i - μ j := by
  linarith [hμ.gap hij.ne, H.radius_le_gap hij, H.2.2.2.2.2.1]
end GlobalTheory.Mom.Standing
