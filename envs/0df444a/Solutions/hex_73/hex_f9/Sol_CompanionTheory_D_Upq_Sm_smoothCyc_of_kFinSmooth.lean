-- Prove2me | solution 1 for CompanionTheory.D.Upq.Sm.smoothCyc_of_kFinSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:25:43.685958+00:00
-- url     : https://prove2.me/submissions/ef064e4c-fbc1-4f80-b4cb-62a2787b2131

import Mathlib
import Definitions.hex_36.hex_bc.Def_Formalism_PeriodIntegrals_LowCyc
import Definitions.hex_e4.hex_bd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LowSmooth
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_be.hex_03.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_IntegralMemOfIsClosed
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Theorems.hex_68.hex_2c.Thm_CompanionTheory_D_Upq_Sm_smoothCyc_of_lowSmooth
import Theorems.hex_d7.hex_a1.Thm_PI_UnitaryGroupMassFormula_LowSmooth_lowSmooth_of_kFinSmooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
open PI.UpqRep
namespace CompanionTheory.D.Upq.Sm
theorem _root_.solution (hK : PI.KFinSmooth) : PI.SmoothCyc :=
  smoothCyc_of_lowSmooth (PI.UnitaryGroupMassFormula.LowSmooth.lowSmooth_of_kFinSmooth hK)
end CompanionTheory.D.Upq.Sm
