-- Prove2me | solution 1 for PI.CoefExt.finrank_iInf_ker_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:24:28.927267+00:00
-- url     : https://prove2.me/submissions/5869946c-9932-4674-a864-54a0488f5d49

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Theorems.hex_23.hex_a9.Thm_PI_CoefExt_iInf_ker_map_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PI PI.CoefExt
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] {ι : Type}
namespace PI.CoefExt
theorem _root_.solution (e : X ≃ₗ[R] Y) (S : ι → X →ₗ[R] X) (S' : ι → Y →ₗ[R] Y)
    (h : ∀ g x, e (S g x) = S' g (e x)) :
    Module.finrank R (⨅ g, LinearMap.ker (S' g - LinearMap.id) : Submodule R Y)
      = Module.finrank R (⨅ g, LinearMap.ker (S g - LinearMap.id) : Submodule R X) := by
  rw [iInf_ker_map_equiv e S S' h, LinearEquiv.finrank_map_eq]
end PI.CoefExt
