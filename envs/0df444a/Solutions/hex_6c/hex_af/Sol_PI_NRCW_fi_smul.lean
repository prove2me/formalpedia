-- Prove2me | solution 1 for PI.NRCW.fi_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:36:29.375051+00:00
-- url     : https://prove2.me/submissions/42e40e34-7dd4-4096-85bc-f6aebc28a79b

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRCW
theorem _root_.solution {D : D7} (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) (o : 𝓞 D.host.E)
    {x : D.host.E} (hx : x ∈ I) : o • x ∈ I := by
  exact (I : Submodule (𝓞 D.host.E) D.host.E).smul_mem o hx
end PI.NRCW
