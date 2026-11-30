-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.bStar_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:14:12.178133+00:00
-- url     : https://prove2.me/submissions/947244f8-59d1-4217-9fb1-132658315b37

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_Mom_InPP_abs_le
import Theorems.hex_4f.hex_76.Thm_GlobalTheory_Mom_Standing_radius_le_bv
import Theorems.hex_36.hex_ec.Thm_GlobalTheory_Mom_Standing_cube_le_bv
import Theorems.hex_01.hex_81.Thm_GlobalTheory_Mom_Standing_entries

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
theorem _root_.solution (H : Standing k r c Ch Cg C₀ P lam bv h q R) (hμ : InPP lam q μ) : bStar μ ≤ 2.02 * bv := by
  have h0 : (1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h1 := H.cube_le_bv
  have h2 : ((2 * r + k + 1 : ℕ) : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 := le_self_pow₀ h0 (by norm_num)
  have h3 := H.radius_le_bv
  have h4 := H.2.2.2.2.2.1
  have h5 : ‖μ‖ ≤ 2 * bv + q := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    rcases lt_or_ge i.val (k - 1) with hi | hi
    · have := (H.entries hμ i).1 hi; constructor <;> linarith
    · have := (H.entries hμ i).2 hi; constructor <;> linarith
  unfold bStar; linarith
end GlobalTheory.Mom.Standing
