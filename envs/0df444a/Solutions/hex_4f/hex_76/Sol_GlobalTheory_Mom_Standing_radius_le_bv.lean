-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.radius_le_bv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:15:48.970134+00:00
-- url     : https://prove2.me/submissions/3698ee8b-7e5a-4b12-98a3-dba9d72e2f6e

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_47.hex_54.Thm_GlobalTheory_Mom_gap_le_bv
import Theorems.hex_78.hex_5a.Thm_GlobalTheory_Mom_IsRange_radius_le
import Theorems.hex_dd.hex_88.Thm_GlobalTheory_Mom_Standing_setup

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
theorem _root_.solution (H : Standing k r c Ch Cg C₀ P lam bv h q R) : 100 * q ≤ h ∧ h ≤ bv :=
  ⟨H.setup.2.2.1.radius_le H.2.2.2.2.2.1, gap_le_bv H.1 H.setup.2.1 H.setup.2.2.1.2.1⟩
end GlobalTheory.Mom.Standing
