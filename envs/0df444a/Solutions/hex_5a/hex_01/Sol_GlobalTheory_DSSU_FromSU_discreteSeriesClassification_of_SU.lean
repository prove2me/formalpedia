-- Prove2me | solution 1 for GlobalTheory.DSSU.FromSU.discreteSeriesClassification_of_SU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:21:23.218232+00:00
-- url     : https://prove2.me/submissions/43d588dc-6d95-4d5e-bb5d-6fc1ef0250fc

import Mathlib
import Definitions.hex_e6.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesSUIff_172eced74ecd2d8f
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitaryStatement
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationUnitaryOfFullStatement
import Definitions.hex_66.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationRankOneStatement
import Definitions.hex_30.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesClassification
import Theorems.hex_88.hex_00.Thm_GlobalTheory_DSSU_FromSU_classS_of_discreteSeriesSU
import Theorems.hex_ba.hex_e6.Thm_GlobalTheory_DSSU_dsClass_iff
import Theorems.hex_02.hex_7f.Thm_GlobalTheory_Published_discreteSeriesClassification_iff
import Theorems.hex_f3.hex_d7.Thm_GlobalTheory_T_classification_of_special_unitary
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_T_classification_rank_one
import Theorems.hex_45.hex_22.Thm_GlobalTheory_T_classification_unitary_of_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DSSU
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.FromSU
namespace GlobalTheory.DSSU.FromSU
theorem _root_.solution :
    GlobalTheory.Published.DiscreteSeriesSU → GlobalTheory.Published.DiscreteSeriesClassification := by
  intro h
  rw [GlobalTheory.Published.discreteSeriesClassification_iff, dsClass_iff]
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact GlobalTheory.T.classification_rank_one.2
  · exact GlobalTheory.T.classification_unitary_of_full n (fun ε => GlobalTheory.T.classification_of_special_unitary n hn ε (classS_of_discreteSeriesSU h n hn ε))
end GlobalTheory.DSSU.FromSU
