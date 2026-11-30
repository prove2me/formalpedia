-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.UG.unimodular_one_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:39:02.516951+00:00
-- url     : https://prove2.me/submissions/43db3f8c-fd5b-47b5-bc1c-bcd318965b29

import Mathlib
import Definitions.hex_39.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsIsomSelfDual
import Definitions.hex_3e.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PairUnitLoc
import Definitions.hex_7f.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsTraceNotMem
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_33.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularGenus_StdLatEqSpan
import Definitions.hex_58.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodularOneGenus
import Theorems.hex_81.hex_b4.Thm_PI_UnitaryGroupMassFormula_CntFormula_UG_unimodOneGenus_of
import Theorems.hex_02.hex_a2.Thm_PI_UnitaryGroupMassFormula_CntFormula_UG_pair_unit_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.UG
open Formalism.HermitianLattices.Ext.L3.WA
namespace PI.UnitaryGroupMassFormula.CntFormula.UG
theorem _root_.solution : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.UnimodOneGenus :=
  unimodOneGenus_of pair_unit_local
end PI.UnitaryGroupMassFormula.CntFormula.UG
