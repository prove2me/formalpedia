-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.gauss_of_det_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:58:30.062494+00:00
-- url     : https://prove2.me/submissions/8aaa25c4-b1b2-4279-bc48-6020c3e59f09

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_a6.hex_6e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_letter_determinant
import Theorems.hex_f8.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_dvd_of_dvd_fraction_field_unit_lead
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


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
theorem _root_.solution (h : DeterminantCoefficientsUnits) : GaussQuotientIntegral := by
  intro R0 _ _ ι _ r A hA n G hdvd
  let _ : LinearOrder (ι × Fin r) :=
    LinearOrder.lift' (Fintype.equivFin (ι × Fin r)) (Fintype.equivFin (ι × Fin r)).injective
  let m : MonomialOrder (ι × Fin r) := MonomialOrder.lex
  obtain ⟨h0, hu⟩ := h R0 ι r A hA
  have hlc : IsUnit (m.leadingCoeff (letterDeterminant R0 A)) := hu _ ((m.degree_mem_support_iff _).2 h0)
  apply dvd_of_dvd_fraction_field_unit_lead m
  · rw [m.leadingCoeff_pow]; exact hlc.pow n
  · rw [map_pow, map_letter_determinant]; exact hdvd
end Formalism.MainNotions.G.WittFrameLocaliserOrders
