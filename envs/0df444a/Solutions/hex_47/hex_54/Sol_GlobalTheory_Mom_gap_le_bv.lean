-- Prove2me | solution 1 for GlobalTheory.Mom.gap_le_bv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:02:29.070124+00:00
-- url     : https://prove2.me/submissions/6b2945cd-2ac4-4c35-bf1f-91456de72795

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_55.hex_6b.Thm_GlobalTheory_Mom_node_gap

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
theorem _root_.solution (hk : 1 ≤ k) (hs : IsShape k r lam bv) (hg : GapAtLeast (sgnCN k r) lam h) : h ≤ bv := by
  have h1 := node_gap hs hg (i := ⟨k - 1, by omega⟩) (j := ⟨k, by omega⟩) le_rfl (show k - 1 < k by omega)
  have h2 := hs.2.2 ⟨k - 1, by omega⟩ le_rfl
  have h3 := hs.2.2 ⟨k, by omega⟩ (show k - 1 ≤ k by omega)
  linarith
end GlobalTheory.Mom
