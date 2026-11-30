-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.hasBasis_nhds_tAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:05.296632+00:00
-- url     : https://prove2.me/submissions/3a8367ec-3188-4d7c-abd1-e64fcf4138fd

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
theorem _root_.solution (a : AEf I) :
    HasBasis (@nhds (AEf I) (tAf I) a) (fun _ => True) fun k => {b | b - a ∈ bas I k} :=
  (ringSubgroupsBasis_bas I).hasBasis_nhds a
end PI.IwaMeasEx.AfT
