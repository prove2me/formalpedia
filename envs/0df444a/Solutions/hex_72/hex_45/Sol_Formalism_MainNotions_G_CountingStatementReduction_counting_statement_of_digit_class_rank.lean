-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.counting_statement_of_digit_class_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:05:16.186341+00:00
-- url     : https://prove2.me/submissions/02954e26-a8b5-49e9-9ede-2fdf09f3419a

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_b3.hex_24.Thm_Formalism_MainNotions_G_CountingStatementReduction_counting_statement_of_digit_class_form
import Theorems.hex_b3.hex_21.Thm_Formalism_MainNotions_G_CountingStatementReduction_restRk_proved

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C : ℝ) (hCYb : 1 ≤ CYb) (hC : 1 ≤ C)
    (h : ∀ X : flipOneThree.Inst, AdmNoK D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs X →
      SegmentWeightedCountingBound C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X) :
    IntegralityFromMetric D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C :=
  counting_statement_of_digit_class_form D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc Cs C hCYb hC fun X hA => ⟨restRk_proved C0 CE1 CE2 X, h X hA⟩
end Formalism.MainNotions.G.CountingStatementReduction
