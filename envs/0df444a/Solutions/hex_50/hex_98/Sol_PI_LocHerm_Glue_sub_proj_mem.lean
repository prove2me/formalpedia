-- Prove2me | solution 1 for PI.LocHerm.Glue.sub_proj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:13:47.492974+00:00
-- url     : https://prove2.me/submissions/51937460-ed28-4ec4-bd93-82cf12992dbe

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
theorem _root_.solution {A B : Submodule E V} (hAB : IsCompl A B) (x : V) :
    x - (A.projectionOnto B hAB x : V) ∈ B := by
  rw [← Submodule.projectionOnto_apply_eq_zero_iff hAB, map_sub,
    Submodule.projectionOnto_apply_left, sub_self]
end PI.LocHerm.Glue
