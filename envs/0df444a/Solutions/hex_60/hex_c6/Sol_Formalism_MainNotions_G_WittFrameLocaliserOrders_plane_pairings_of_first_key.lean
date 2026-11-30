-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.plane_pairings_of_first_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:19.343563+00:00
-- url     : https://prove2.me/submissions/a76b5d0d-8151-4d65-98c8-0d3956e3d232

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cc.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_zero_mem_order_one
import Theorems.hex_1d.hex_5e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_twisted_row_even
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops
import Theorems.hex_a3.hex_1e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_dual_row
import Theorems.hex_6e.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_third_key_residue_eq_zero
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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (h : ExplicitMinorsOrderRemaining) : RowsPairOnPlanes := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV g g' hg hg' s hs
  have hn : Even n' := hH.2.2.2.2
  have hA : RowsEvenTopsBefore Fr (s.val : ℤ) := window_holds_even_tops n' r Fr L₁ N₁ hV hn (by have := hH.2.1; omega) (s.val : ℤ)
  refine ⟨fun hE c hc => h p n' r k O S hO hH Fr L₁ N₁ hV g g' hg hg' s hs hE c hc, fun hE l => ?_⟩
  have hEz : ¬ Even (s.val : ℤ) := fun h => hE ((Int.even_coe_nat _).mp h)
  have e := residue_zero_mem_order_one S _ (third_key_residue_eq_zero S Fr hH.2.2.1 hg hg' hn _ hEz hA l)
  have e2 : subst p n' O S.w n' r g' (pairingKey p O Fr g (s.val : ℤ) l) = MvPolynomial.map (algebraMap O (KK O))
      (∑ c : Fin k, integralPrimalRow p n' O S.w r (g'⁻¹ * g) (Arow Fr (s.val : ℤ) l.val) c ^ rowPowerExponent p Fr (s.val : ℤ) l.val *
        dualRowIntegral S.w r g' g (s.val : ℤ) c) := by
    unfold pairingKey
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, subst_twisted_row_even S.w r g hg' hn _ (hA l.val l.isLt).1,
      substitute_dual_row S.w r g' hg hn _ hEz]
  rw [← e2] at e
  exact e
end Formalism.MainNotions.G.WittFrameLocaliserOrders
