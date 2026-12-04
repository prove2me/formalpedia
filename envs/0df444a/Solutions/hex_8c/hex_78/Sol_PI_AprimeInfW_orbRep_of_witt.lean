-- Prove2me | solution 1 for PI.AprimeInfW.orbRep_of_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:20:21.890741+00:00
-- url     : https://prove2.me/submissions/5bf193c8-52e0-4ab7-8d83-25a446d6ca21

import Mathlib
import Definitions.hex_4f.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbRepOf
import Definitions.hex_ff.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HaarUniqInfHolds
import Definitions.hex_c8.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_KerMeasHolds
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_90.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbAll
import Theorems.hex_8e.hex_ca.Thm_PI_AprimeInfW_haarUniqInf_holds
import Theorems.hex_06.hex_9e.Thm_PI_AprimeInfW_hinfFin_of
import Theorems.hex_d5.hex_df.Thm_PI_AprimeInfW_kerMeas_holds
import Theorems.hex_8d.hex_dd.Thm_PI_AprimeInfW_orbRep_of
import Theorems.hex_92.hex_ce.Thm_PI_AprimeInfW_regI_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW
namespace PI.AprimeInfW
theorem _root_.solution (hW : WittInf) (hC : MassDataMassesW.HinfCompact) : OrbRep :=
  orbRep_of kerMeas_holds haarUniqInf_holds (regI_of hW) (hinfFin_of hC)
end PI.AprimeInfW
