-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sum_rpow_neg_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:41.864971+00:00
-- url     : https://prove2.me/submissions/8494bc40-0958-4dc6-86d5-7ada27d9b061

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Theorems.hex_39.hex_6f.Thm_Formalism_MainNotions_BridgeLemma_sum_inv_sq_le_one_of_two_le
import Theorems.hex_03.hex_f0.Thm_Formalism_MainNotions_BridgeLemma_rpow_neg_le_two_pow_inv_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain Ideal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (T : Finset ℕ) (hT : ∀ n ∈ T, 2 ≤ n) (s : ℝ) (hs : 2 ≤ s) :
    ∑ n ∈ T, (n : ℝ) ^ (-s) ≤ 2 ^ (2 - s) := by
  calc ∑ n ∈ T, (n : ℝ) ^ (-s) ≤ ∑ n ∈ T, 2 ^ (2 - s) * ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum (fun n hn => rpow_neg_le_two_pow_inv_sq n (hT n hn) s hs)
    _ = 2 ^ (2 - s) * ∑ n ∈ T, ((n : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 2 ^ (2 - s) * 1 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_one_of_two_le T hT) (by positivity)
    _ = 2 ^ (2 - s) := mul_one _
end Formalism.MainNotions.BridgeLemma
