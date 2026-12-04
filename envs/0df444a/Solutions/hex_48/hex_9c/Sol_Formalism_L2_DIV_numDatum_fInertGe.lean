-- Prove2me | solution 1 for Formalism.L2.DIV.numDatum_fInertGe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:37:43.744181+00:00
-- url     : https://prove2.me/submissions/fe2823c4-53b3-4c0e-a3a3-463879411ade

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Theorems.hex_f1.hex_c4.Thm_Formalism_L2_DIV_lpF_ge
import Theorems.hex_f8.hex_9e.Thm_Formalism_L2_DIV_NumDatum_sum_orbit_total
import Theorems.hex_8f.hex_02.Thm_Formalism_L2_DIV_NumDatum_k_sub_one_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
namespace Formalism.L2.DIV
theorem _root_.solution : NumDatum.FInertGe := by
  intro N j p hp _ hw
  have hk := N.k_sub_one_nonneg
  unfold NumDatum.FInert
  split_ifs with h
  · exact le_rfl
  · have hn : (0 : ℝ) < (N.ordP p : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [le_div_iff₀ hn]
    have h1 : ∀ z : RPl N.R, (∑ s : ZMod (N.ordP p), ((N.R.k : ℝ) - 1) * N.w j (N.pos p z s.val)) / ((p : ℝ) ^ 2 - 1) ≤
        N.FOrb j p z := fun z =>
      lpF_ge p (N.ordP p) _ hp.two_le (fun s => mul_nonneg hk (hw _))
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun z _ => h1 z)
    rw [← Finset.sum_div, ← Finset.sum_div, N.sum_orbit_total p (fun z => ((N.R.k : ℝ) - 1) * N.w j z)]
    ring
end Formalism.L2.DIV
