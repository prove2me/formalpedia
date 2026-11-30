-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.stmt_of_rests
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:11.971913+00:00
-- url     : https://prove2.me/submissions/3a4798db-45ca-479b-a63b-c9eb424aaaff

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_53.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_Lemma4OfRemainingStatements
import Theorems.hex_dc.hex_f0.Thm_Formalism_MainNotions_G_symbolGeneratorData_lemma4_of_remaining_statements
import Theorems.hex_c6.hex_3a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisibility_of_field_lemma
import Theorems.hex_9f.hex_d2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_lemma_holds
import Theorems.hex_d1.hex_f3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_segment_statement_holds
import Theorems.hex_42.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_splitting_package_holds
import Theorems.hex_6d.hex_e1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_theta_kernel_expansion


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz : ℝ)
    (h : admitted D CLa Ck Crk Cdeg → RestModel ∧ RestDivM CLa' CD Csz ∧ GeneratorSpanInclusion ∧ GeneratorImageIsSymbol ∧ RestMon ∧ RestPh) :
    Stmt D CLa Ck Crk Cdeg CLa' CD Csz := by
  intro hA
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h hA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE, _⟩ := hA
  exact ⟨theta_kernel_expansion D, splitting_package_holds D, segment_statement_holds D, order_lemma_holds D,
    divisibility_of_field_lemma D hE, lemma4_of_remaining_statements D CLa' CD Csz h1 h2 h3 h4 h5 h6⟩
end Formalism.MainNotions.G.symbolGeneratorData
