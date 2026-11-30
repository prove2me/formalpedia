-- Prove2me | solution 1 for PI.LocHerm.Glue.mem_of_proj_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:02:06.086052+00:00
-- url     : https://prove2.me/submissions/f48a795b-d510-4993-9e54-61dbfd3e5d2d

import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
import Definitions.hex_22.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_MemOfProjEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.Glue
variable {E : Type} [CommRing E] {V : Type} [AddCommGroup V] [Module E V]
namespace PI.LocHerm.Glue
theorem _root_.solution {A B : Submodule E V} (hAB : IsCompl A B) {x : V}
    (h : (A.projectionOnto B hAB x : V) = 0) : x ∈ B := by
  exact (Submodule.projectionOnto_apply_eq_zero_iff hAB).1 (Subtype.ext h)
end PI.LocHerm.Glue
