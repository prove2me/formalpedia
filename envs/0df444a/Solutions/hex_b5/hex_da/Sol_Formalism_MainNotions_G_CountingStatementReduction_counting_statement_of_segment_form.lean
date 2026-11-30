-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.counting_statement_of_segment_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:03:23.706855+00:00
-- url     : https://prove2.me/submissions/c9db0825-7b0f-48f2-9cd0-c344e32045de

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_49.hex_d4.Thm_Formalism_MainNotions_G_CountingStatementReduction_counting_statement_of_block_form
import Theorems.hex_58.hex_17.Thm_Formalism_MainNotions_G_CountingStatementReduction_block_form_of_segment_form
import Theorems.hex_63.hex_5d.Thm_Formalism_MainNotions_G_GLWeightTheory_counting_statement_of_block_form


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
    (h : BlockFormSegmentRemaining C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X) : Conclusion1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X :=
  counting_statement_of_block_form D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X (block_form_of_segment_form C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X h)
end Formalism.MainNotions.G.CountingStatementReduction
