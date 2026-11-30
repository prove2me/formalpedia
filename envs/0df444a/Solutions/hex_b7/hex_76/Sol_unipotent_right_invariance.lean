-- Prove2me | solution 1 for unipotent_right_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:11:27.301023+00:00
-- url     : https://prove2.me/submissions/005b346b-cb22-486d-a308-acef8f909541

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Definitions.hex_95.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_UnipotentRightInvariance
import Theorems.hex_a6.hex_86.Thm_WlocSk_WRI_hmeas_right
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_92.hex_39.Thm_WlocSk_HM_compactW
import Theorems.hex_a2.hex_bf.Thm_WlocSk_HM_haar_unique
import Theorems.hex_b9.hex_3b.Thm_WlocSk_HM_uw_clsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal
open WlocSk.HM WlocSk.WRI
theorem _root_.solution : WlocSk.WRightInv := by
  intro k r z μW hz hT hH _ h hh
  obtain ⟨c, -, -, hμ⟩ := haar_unique _ (uw_clsub z) μW hH
  rw [hμ, Measure.map_smul, hmeas_right _ _ (compactW z hz hT) h hh]
