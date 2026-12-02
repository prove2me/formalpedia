-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.counting_statement_of_digit_class_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:37:13.924545+00:00
-- url     : https://prove2.me/submissions/01a3ec95-3d84-4a7f-8fe9-42fb9607e477

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_80.hex_75.Thm_Formalism_MainNotions_G_CountingStatementReduction_admissible_without_key_of_admissible
import Theorems.hex_01.hex_ce.Thm_Formalism_MainNotions_G_CountingStatementReduction_counting_statement_of_digit_class_rank_form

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C : ℝ) (hCYb : 1 ≤ CYb) (hC : 1 ≤ C)
    (h : ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X →
      RestRk C0 CE1 CE2 X ∧ SegmentWeightedCountingBound C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X) :
    IntegralityFromMetric D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C := fun X hA =>
  counting_statement_of_digit_class_rank_form D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X hCYb hC (admissible_without_key_of_admissible hA).2.2.2.2.2.2
    (h X (admissible_without_key_of_admissible hA)).1 (h X (admissible_without_key_of_admissible hA)).2
end Formalism.MainNotions.G.CountingStatementReduction
