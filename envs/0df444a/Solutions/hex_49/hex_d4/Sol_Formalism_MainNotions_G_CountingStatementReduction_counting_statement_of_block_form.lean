-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.counting_statement_of_block_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:57:58.429964+00:00
-- url     : https://prove2.me/submissions/4a928582-3ab1-4753-9f8c-5e85905c2181

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_72.hex_8d.Thm_Formalism_MainNotions_G_CountingStatementReduction_badShare_le_of_goodShare
import Theorems.hex_26.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_segSub_good
import Theorems.hex_eb.hex_3b.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanBox_mono
import Theorems.hex_ee.hex_83.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanKapT_eq
import Theorems.hex_0b.hex_fe.Thm_Formalism_MainNotions_G_CountingStatementReduction_counting_statement_small_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst)
    (h : RemainingCountingStatement C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X) : Conclusion1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X := by
  by_cases hY : X.L.Y ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁
  · exact counting_statement_small_range D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X hY
  · intro hH
    obtain ⟨κ, hκ, hmean⟩ := h hH (not_le.mp hY)
    rw [meanKapT_eq]
    refine (meanBox_mono X _ κ fun aTop ha aPlus hp => ?_).trans hmean
    obtain ⟨h0, L₂, hg, hr⟩ := hκ aTop ha aPlus hp
    exact badShare_le_of_goodShare h0 ⟨_, segSub_good X.O X.p X.r (X.S C0 CE1 CE2) aTop aPlus X.m _ L₂ hg, hr⟩
end Formalism.MainNotions.G.CountingStatementReduction
