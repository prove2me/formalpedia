-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HCFdegRGap.hCFdegRGap_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:10:16.720651+00:00
-- url     : https://prove2.me/submissions/01552ef2-b3bf-49f5-965c-9c59dac82619

import Definitions.hex_6e.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGap
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
import Theorems.hex_fe.hex_2e.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_muCD_eq_smul
import Theorems.hex_04.hex_cb.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_thrStar_lt
import Theorems.hex_b5.hex_1b.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_fdeg_cd_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HCFdegRGap
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.HCFdegRGap
theorem _root_.solution : HCFdegRGap := by
  intro cd s hc N ε lam h hp hq hlam hgap hh H _ _ σ w hσ hw
  rw [← muCD_eq_smul cd s hc ε]
  exact fdeg_cd_gap hp hq hlam hgap (thrStar_lt ε hp hq hh) hσ hw
end PI.UnitaryGroupMassFormula.HCFdegRGap
