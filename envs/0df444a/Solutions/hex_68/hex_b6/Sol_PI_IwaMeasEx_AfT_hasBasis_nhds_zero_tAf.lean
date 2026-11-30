-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.hasBasis_nhds_zero_tAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:46.650132+00:00
-- url     : https://prove2.me/submissions/195cf1aa-b43d-4c06-8807-91aa68b7e765

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)
namespace PI.IwaMeasEx.AfT
theorem _root_.solution :
    HasBasis (@nhds (AEf I) (tAf I) 0) (fun _ => True) fun k => (bas I k : Set (AEf I)) :=
  (ringSubgroupsBasis_bas I).hasBasis_nhds_zero
end PI.IwaMeasEx.AfT
