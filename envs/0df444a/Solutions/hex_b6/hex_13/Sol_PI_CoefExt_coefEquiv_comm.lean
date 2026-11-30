-- Prove2me | solution 1 for PI.CoefExt.coefEquiv_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:40:45.047206+00:00
-- url     : https://prove2.me/submissions/9ace8e0e-9f5c-4dd3-a71c-d2f2badd51ef

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Theorems.hex_0d.hex_0d.Thm_PI_CoefExt_coefEquiv_tmul
import Theorems.hex_f5.hex_15.Thm_PI_CoefExt_mulVec_map_smul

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
variable {Qp LL LL' BB : Type} [Field Qp] [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
  [Algebra LL LL'] [IsScalarTower Qp LL LL'] [AddCommGroup BB] [Module Qp BB] {k : ℕ}
namespace PI.CoefExt
theorem _root_.solution (A : Matrix (Fin k) (Fin k) LL) (β : BB →ₗ[Qp] BB)
    (x : LL' ⊗[LL] ((Fin k → LL) ⊗[Qp] BB)) :
    coefEquiv ((actT A β).baseChange LL' x) = actT (A.map (algebraMap LL LL')) β (coefEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul v b =>
      rw [LinearMap.baseChange_tmul]
      simp only [actT, AlgebraTensorModule.map_tmul, coefEquiv_tmul, Matrix.toLin'_apply]
      rw [mulVec_map_smul]
end PI.CoefExt
