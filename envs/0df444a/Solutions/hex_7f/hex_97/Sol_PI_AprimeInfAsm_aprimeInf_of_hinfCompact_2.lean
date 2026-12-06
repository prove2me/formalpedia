-- Prove2me | solution 2 for PI.AprimeInfAsm.aprimeInf_of_hinfCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:24:18.226496+00:00
-- url     : https://prove2.me/submissions/01c3e4c9-fad3-426c-b3c4-ee2b713e2029

import Mathlib
import Definitions.hex_e3.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_Assembly
import Definitions.hex_40.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExEnd
import Definitions.hex_be.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridge
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AprimeInf
import Theorems.hex_d9.hex_0c.Thm_PI_AprimeInfAsm_aprimeInf_of_grp
import Theorems.hex_0f.hex_bc.Thm_PI_AprimeInfW_expProdU_holds
import Theorems.hex_e2.hex_fa.Thm_PI_AprimeInfW_grpStd_full
import Theorems.hex_af.hex_ee.Thm_PI_AprimeInfW_nuBridge
import Theorems.hex_91.hex_ff.Thm_PI_AprimeInfW_placeJacAll_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfAsm
open PI.AprimeInfW
namespace PI.AprimeInfAsm
theorem _root_.solution (hC : MassDataMassesW.HinfCompact) (hV : GaugeVolUD) : Formalism.L2.SG.Pf.NcReal.AprimeInf :=
  aprimeInf_of_grp hC (grpStd_full expProdU_holds hV) nuBridge placeJacAll_holds
end PI.AprimeInfAsm
