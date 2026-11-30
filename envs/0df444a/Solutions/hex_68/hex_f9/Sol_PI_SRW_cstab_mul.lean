-- Prove2me | solution 1 for PI.SRW.cstab_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:26:43.343704+00:00
-- url     : https://prove2.me/submissions/eda253c8-0978-436b-883d-0ff20389a4ec

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_bf.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTraceSurjective_IsTrMulConjOfMem
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
open PI PI.SRW
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.SRW
theorem _root_.solution {I J : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (hI : CStab I) (hJ : CStab J) :
    CStab (I * J) := by
  intro x hx
  refine FractionalIdeal.mul_induction_on (C := fun y => star y ∈ I * J) hx ?_ ?_
  · intro i hi j hj
    rw [star_mul']
    exact FractionalIdeal.mul_mem_mul (hI i hi) (hJ j hj)
  · intro y z hy hz
    rw [star_add]
    exact Submodule.add_mem _ hy hz
end PI.SRW
