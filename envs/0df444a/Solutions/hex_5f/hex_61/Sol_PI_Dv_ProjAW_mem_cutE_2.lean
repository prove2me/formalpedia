-- Prove2me | solution 2 for PI.Dv.ProjAW.mem_cutE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:24.774486+00:00
-- url     : https://prove2.me/submissions/eba67f61-7860-4d04-a308-eaf02034f2bb

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_95.hex_dd.Def_Formalism_PeriodIntegrals_IdxCalc
import Definitions.hex_4b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LengthIndex_LenAtEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.ProjAW
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable (A : HLat K)
theorem solution (f : Module.End K A.V) (M : Submodule (𝓞 K) A.V) (x : A.V) :
    x ∈ cutE A f M ↔ x ∈ M ∧ x ∈ LinearMap.range f := by 
  exact Iff.rfl
