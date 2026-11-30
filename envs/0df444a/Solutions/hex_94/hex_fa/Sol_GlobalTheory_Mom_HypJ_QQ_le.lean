-- Prove2me | solution 1 for GlobalTheory.Mom.HypJ.QQ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:16:44.961879+00:00
-- url     : https://prove2.me/submissions/4d9888f5-9bac-4c33-829b-bd3f57159416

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
namespace HypJ
theorem _root_.solution {j : ℕ} (hJ : HypJ k r bv j) : QQ r bv ≤ (6 * bv) ^ (2 * (2 * r + 2)) := by
  have h0 : (1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h2 : ((2 * r + k + 1 : ℕ) : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 := le_self_pow₀ h0 (by norm_num)
  have h3 : (2 * r + 1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h4 := hJ.2
  have h5 : (1 : ℝ) ≤ (6 * bv) ^ (2 * (2 * r + 2) - 2) := one_le_pow₀ (by linarith)
  have h6 : 4 + 9 * (2 * r + 2 : ℝ) ≤ (6 * bv) ^ 2 := by nlinarith
  rw [QQ, show 2 * (2 * r + 2) = 2 + (2 * (2 * r + 2) - 2) by omega, pow_add, Nat.add_sub_cancel_left]
  nlinarith
end HypJ
end GlobalTheory.Mom
