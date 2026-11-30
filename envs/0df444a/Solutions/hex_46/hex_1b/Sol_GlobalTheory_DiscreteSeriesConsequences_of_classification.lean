-- Prove2me | solution 1 for GlobalTheory.DiscreteSeriesConsequences.of_classification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:28:55.071033+00:00
-- url     : https://prove2.me/submissions/b8b0faab-c562-4fbf-b495-5eb66950147d

import Mathlib
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConsequencesOfDsClass
import Definitions.hex_9e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OfClassification
import Theorems.hex_d1.hex_d6.Thm_GlobalTheory_ClassificationConsequences_consequences_of_dsClass
import Theorems.hex_02.hex_7f.Thm_GlobalTheory_Published_discreteSeriesClassification_iff
import Theorems.hex_38.hex_46.Thm_GlobalTheory_Published_discreteSeriesUpqExists_iff_dsExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscreteSeriesConsequences
namespace GlobalTheory.DiscreteSeriesConsequences
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesClassification → GlobalTheory.Dec.LowKMultOne ∧ GlobalTheory.Dec.DSInfChar ∧
    GlobalTheory.Dec.DSExists ∧ GlobalTheory.Dec.DSUnique ∧ GlobalTheory.Published.DiscreteSeriesUpqExists := by
  intro h
  obtain ⟨hE, -, hU, hI, hM, -, -⟩ :=
    GlobalTheory.ClassificationConsequences.consequences_of_dsClass (GlobalTheory.Published.discreteSeriesClassification_iff.1 h)
  exact ⟨hM, hI, hE, hU, GlobalTheory.Published.discreteSeriesUpqExists_iff_dsExists.2 hE⟩
end GlobalTheory.DiscreteSeriesConsequences
