-- Prove2me | solution 1 for PI.LocMassTypW.index_formula_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:57:20.809716+00:00
-- url     : https://prove2.me/submissions/d6f4f709-2b8f-4d3a-b3f0-7dfa8b4237b6

import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Definitions.hex_12.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxTop
import Theorems.hex_17.hex_b5.Thm_PI_LocMassTypW_congruence_subgroup_measurable
import Theorems.hex_07.hex_54.Thm_PI_LocMassTypW_unipotent_orbit_measurable
import Theorems.hex_14.hex_1b.Thm_PI_LocMassTypW_unipotent_orbit_count
import Theorems.hex_74.hex_4c.Thm_PI_LocMassTypW_stepIdx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
namespace PI.LocMassTypW
theorem _root_.solution (hL : CongruenceSubgroupLift) (hU : KUnip1) : StepIdx :=
  stepIdx_of hL hU congruence_subgroup_measurable unipotent_orbit_measurable unipotent_orbit_count
end PI.LocMassTypW
