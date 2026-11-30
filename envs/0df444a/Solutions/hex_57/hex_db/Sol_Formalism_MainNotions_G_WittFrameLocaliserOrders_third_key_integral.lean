-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.third_key_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:25.729552+00:00
-- url     : https://prove2.me/submissions/dd2a5042-6162-4ab3-80b7-7a659decb89b

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_1b.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_integral_map_mem_integral
import Theorems.hex_ab.hex_84.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_integral_primal_variable
import Theorems.hex_fe.hex_80.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_twisted_inverse_row
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (Fr : Frames n' r) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (s : ℤ) (l : Fin r) :
    InA (pairingKey p O Fr g s l) := by
  have h : pairingKey p O Fr g s l = MvPolynomial.map (algebraMap O (KK O))
      (∑ c : Fin k, twistedRowIntegral p O g (Arow Fr s l.val) c ^ rowPowerExponent p Fr s l.val *
        (∑ c' : Fin k, X (posOf n' s, c') * C (algebraMap (WF p n') O (sigPow p n' s (g⁻¹ c c'))))) := by
    unfold pairingKey
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_pow, map_integral_primal_variable, map_twisted_inverse_row hg]
  rw [h]
  exact integral_map_mem_integral _
end Formalism.MainNotions.G.WittFrameLocaliserOrders
