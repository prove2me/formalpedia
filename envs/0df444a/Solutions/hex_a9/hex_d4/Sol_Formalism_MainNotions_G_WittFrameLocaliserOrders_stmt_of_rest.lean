-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.stmt_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:02:38.749298+00:00
-- url     : https://prove2.me/submissions/90502401-2d14-408d-8c28-8b932caa9938

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_6d.hex_e1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_theta_kernel_expansion
import Theorems.hex_42.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_splitting_package_holds
import Theorems.hex_d1.hex_f3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_segment_statement_holds
import Theorems.hex_9f.hex_d2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_lemma_holds
import Theorems.hex_c6.hex_3a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisibility_of_field_lemma
import Theorems.hex_77.hex_7a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_real_bound_reduced_to_symbols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz : ℝ)
    (hS : SymbolRealisabilityRemaining D CLa' CD Csz) : Stmt D CLa Ck Crk Cdeg CLa' CD Csz := by
  intro hA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE, _⟩ := hA
  exact ⟨theta_kernel_expansion D, splitting_package_holds D, segment_statement_holds D, order_lemma_holds D, divisibility_of_field_lemma D hE,
    real_bound_reduced_to_symbols D CLa' CD Csz hS⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
