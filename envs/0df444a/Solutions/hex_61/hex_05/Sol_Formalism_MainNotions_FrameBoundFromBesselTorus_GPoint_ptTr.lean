-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.GPoint_ptTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:03.226858+00:00
-- url     : https://prove2.me/submissions/183563f7-8ffb-4dd1-ac96-32cdcc02f049

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Theorems.hex_44.hex_fd.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_prod_filter_lt
import Theorems.hex_2b.hex_9c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_prod_range_tF_sq
import Theorems.hex_83.hex_b9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two
import Theorems.hex_42.hex_39.Thm_P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_sum_range_sub_mul_two__38754a6113a6
import Theorems.hex_36.hex_a9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_leadMinor_ptTr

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
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (T T' : ℝ) (γ : Point ℂ (r + 1)) :
    Gpt (τ ^ 2 * T) (τ ^ 2 * T') (ptTr κ τ hκ hτ γ) = κ ^ (2 * r * (r + 1)) * τ ^ (4 * (r + 1)) * Gpt T T' γ := by
  unfold Gpt
  rw [leadMinor_ptTr, leadMinor_ptTr, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, prod_filter_lt (fun a => tF r κ τ a ^ 2) _ le_rfl,
    prod_filter_lt (fun a => tF r κ τ a ^ 2) _ (Nat.le_succ r), prod_range_tF_sq, prod_range_tF_sq,
    sum_range_sub_mul_two, sum_range_sub_mul_two']
  ring
end Formalism.MainNotions.FrameBoundFromBesselTorus
