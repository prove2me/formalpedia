-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RowsInh.gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:03:04.573766+00:00
-- url     : https://prove2.me/submissions/c565b619-4d09-4464-984e-420a0acd8a05

import Mathlib
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotInhAbsOfGamLe
import Theorems.hex_3f.hex_a9.Thm_GlobalTheory_Core_Rk_Row_of_imp
import Theorems.hex_c0.hex_77.Thm_GlobalTheory_Core_Rk_RKFam_of_imp
import Theorems.hex_f7.hex_33.Thm_GlobalTheory_Core_Rk_Inh_of_imp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
variable (E : D7 → ℝ → ℝ → Prop)
variable {E}
namespace GlobalTheory.Core.Rk
namespace RowsInh
theorem _root_.solution (h : RowsInh) : InhG GapE ∧ InhG TrivialRankCondition ∧ InhG LedE :=
  ⟨Inh.of_imp (fun _ _ _ h => h.1) h.1, Inh.of_imp (fun _ _ _ _ => trivial) h.1, Inh.of_imp (fun _ _ _ h => h.2) h.1⟩
end RowsInh
end GlobalTheory.Core.Rk
