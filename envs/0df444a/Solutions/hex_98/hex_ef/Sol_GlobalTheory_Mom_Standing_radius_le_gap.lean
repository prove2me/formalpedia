-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.radius_le_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:13:05.7503+00:00
-- url     : https://prove2.me/submissions/d88f4651-f037-4b11-9d68-0018dbf0e5f3

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_dd.hex_88.Thm_GlobalTheory_Mom_Standing_setup
import Theorems.hex_67.hex_d0.Thm_GlobalTheory_Mom_IsRange_le_gap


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
theorem _root_.solution (H : Standing k r c Ch Cg C₀ P lam bv h q R) {i j : Fin (2 * r + k + 1)} (hij : i < j) :
    100 * q ≤ lam i - lam j :=
  H.setup.2.2.1.le_gap H.setup.2.1 hij
end GlobalTheory.Mom.Standing
