-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.card_rootPat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:42:03.251434+00:00
-- url     : https://prove2.me/submissions/d21b9de7-a93c-4f4a-b6f9-f9cb703d8f64

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Theorems.hex_07.hex_5d.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_rootPat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (γ : Point ℂ (r + 1)) : 2 * (rootPat γ).card ≤ r * (r + 1) := by
  have h1 : (rootPat γ).card = ∑ b ∈ range (r + 1), ∑ a ∈ Ico (frStart γ.1 b) b, 1 := by
    rw [Finset.card_eq_sum_ones]; exact sum_rootPat (fun _ _ => 1) γ
  have h2 : ∑ b ∈ range (r + 1), ∑ a ∈ Ico (frStart γ.1 b) b, (1 : ℕ) ≤ ∑ b ∈ range (r + 1), b :=
    Finset.sum_le_sum fun b _ => by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; exact Nat.sub_le _ _
  have h3 := Finset.sum_range_id_mul_two (r + 1)
  rw [Nat.add_sub_cancel] at h3
  rw [h1]
  calc 2 * ∑ b ∈ range (r + 1), ∑ a ∈ Ico (frStart γ.1 b) b, 1 ≤ 2 * ∑ b ∈ range (r + 1), b := by omega
    _ = r * (r + 1) := by rw [mul_comm, h3, mul_comm]
end Formalism.MainNotions.FrameBoundFromBesselTorus
