-- Prove2me | solution 1 for GlobalTheory.Mom.node_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:28.484635+00:00
-- url     : https://prove2.me/submissions/c62d59ed-c9dd-4f8e-b277-43d52c19efbc

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_39.hex_b9.Thm_GlobalTheory_Mom_sgnCN_succ_ne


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
theorem _root_.solution (hs : IsShape k r lam bv) (hg : GapAtLeast (sgnCN k r) lam h) {i j : Fin (2 * r + k + 1)}
    (hi : k - 1 ≤ i.val) (hij : i < j) : h ≤ lam i - lam j := by
  have hij' : i.val < j.val := hij
  let i' : Fin (2 * r + k + 1) := ⟨i.val + 1, by omega⟩
  have h1 : lam i' < lam i := hs.1.1 (show i < i' from Nat.lt_succ_self i.val)
  have h2 : lam j ≤ lam i' := by
    rcases (show i' ≤ j from hij').eq_or_lt with e | e
    · rw [e]
    · exact (hs.1.1 e).le
  have h3 := hg i i' (sgnCN_succ_ne hi rfl)
  rw [abs_of_pos (by linarith)] at h3
  linarith
end GlobalTheory.Mom
