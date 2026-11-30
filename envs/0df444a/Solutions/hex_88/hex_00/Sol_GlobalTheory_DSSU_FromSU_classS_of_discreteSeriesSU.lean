-- Prove2me | solution 1 for GlobalTheory.DSSU.FromSU.classS_of_discreteSeriesSU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:47:34.348461+00:00
-- url     : https://prove2.me/submissions/9ad01f35-a068-44ff-8027-bed62ebdf6f9

import Mathlib
import Definitions.hex_e6.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesSUIff_172eced74ecd2d8f
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitaryStatement
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationUnitaryOfFullStatement
import Definitions.hex_66.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationRankOneStatement
import Definitions.hex_30.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesClassification
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4d.hex_43.Thm_GlobalTheory_Published_discreteSeriesSU_iff
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_T_classification_rank_one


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
theorem _root_.solution (h : GlobalTheory.Published.DiscreteSeriesSU) (n : ℕ) (hn : 1 ≤ n) (ε : Fin n → Bool) : ClassS ε := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    exact GlobalTheory.T.classification_rank_one.1 ε
  · exact (GlobalTheory.Published.discreteSeriesSU_iff.mp h) n h2 ε
end GlobalTheory.DSSU.FromSU
