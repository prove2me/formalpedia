-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:05.830147+00:00
-- url     : https://prove2.me/submissions/f6ae3887-82ea-4e3a-9460-37c2dc4ff87b

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_90.hex_f4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_normDeg_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {O : Type} [CommRing O] [IsDomain O] {n' k : ℕ}
variable {w : O} {r : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {P Q : MvPolynomial (TV n' k) (KK O)} (hP : bx_Gr w r P) (hQ : bx_Gr w r Q) : bx_Gr w r (P * Q) :=
  fun m => by
    choose a ha using hP
    choose b hb using hQ
    refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, a x.1 * b x.2, ?_⟩
    rw [coeff_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hm : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [ha, hb, ← map_mul, ← hm, bx_normDeg_add, pow_add]
    congr 1
    ring
end Formalism.MainNotions.G.WittFrameLocaliserOrders
