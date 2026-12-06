-- Prove2me | solution 1 for PI.AprimeInfW.aprimeInf_of_pushSteps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:20:47.472547+00:00
-- url     : https://prove2.me/submissions/b1e30225-176f-4297-9687-f68f56a52a05

import Mathlib
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
import Definitions.hex_e7.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SdTestC
import Definitions.hex_cf.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AprimeInfOfLeaves
import Definitions.hex_30.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushTop
import Theorems.hex_6d.hex_01.Thm_PI_AprimeInfW_ainfValue_of
import Theorems.hex_32.hex_4b.Thm_PI_AprimeInfW_aprimeInfS_of
import Theorems.hex_b0.hex_da.Thm_PI_AprimeInfW_aprimeInf_iff
import Theorems.hex_01.hex_24.Thm_PI_AprimeInfW_pushInf_of_pushLFin_of_orbUniq_of_constTest
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
theorem solution (hE : ExInf) (hL : PushLFin) (hU : OrbUniq) (hC : ConstTest)
    (hW : WeilInf) (hH : HtotInf) (hG : GinfTest) : Formalism.L2.SG.Pf.NcReal.AprimeInf := by
  exact aprimeInf_iff.2 (aprimeInfS_of (ainfValue_of hE (pushInf_of_pushLFin_of_orbUniq_of_constTest hL hU hC) hW hH) hG)
