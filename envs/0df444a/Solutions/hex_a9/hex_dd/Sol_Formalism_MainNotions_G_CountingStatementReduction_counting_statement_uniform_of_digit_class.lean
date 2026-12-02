-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.counting_statement_uniform_of_digit_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:07:44.667506+00:00
-- url     : https://prove2.me/submissions/b4798813-12e2-4ceb-90bf-76aab14e81a9

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_72.hex_45.Thm_Formalism_MainNotions_G_CountingStatementReduction_counting_statement_of_digit_class_rank
import Theorems.hex_b4.hex_a1.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_mono_ge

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : DigitClassRemainingUniform D) : IntegralityFromMetricForLargeConstants D :=
  thr_mono_ge (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hY h1 Ckap Cs => by
    obtain ⟨C, hC, h2⟩ := h1 Ckap Cs
    exact ⟨C, zero_lt_one.trans_le hC, counting_statement_of_digit_class_rank D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C hY hC h2⟩) h
end Formalism.MainNotions.G.CountingStatementReduction
