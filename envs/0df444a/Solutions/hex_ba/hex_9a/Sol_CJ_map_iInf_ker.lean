-- Prove2me | solution 1 for CJ.map_iInf_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:23:29.388278+00:00
-- url     : https://prove2.me/submissions/1dda94f4-9127-4c0f-8562-88ca6b14930c

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open CJ
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
namespace CJ
theorem _root_.solution {J : Type} (e : X ≃ₗ[R] Y) (N : J → X →ₗ[R] X) (N' : J → Y →ₗ[R] Y)
    (h : ∀ j x, e (N j x) = N' j (e x)) :
    (⨅ j, LinearMap.ker (N j)).map (e : X →ₗ[R] Y) = ⨅ j, LinearMap.ker (N' j) := by
  ext y
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearEquiv.coe_coe]
  refine forall_congr' fun j => ?_
  constructor
  · intro hy
    have := congrArg e hy
    rwa [h, LinearEquiv.apply_symm_apply, map_zero] at this
  · intro hy
    apply e.injective
    rw [h, LinearEquiv.apply_symm_apply, hy, map_zero]
end CJ
