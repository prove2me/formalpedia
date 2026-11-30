-- Prove2me | solution 1 for CJ.mem_extS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:11:10.555669+00:00
-- url     : https://prove2.me/submissions/d08486d1-5dbe-4679-9bad-200450285ddb

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_ce.hex_7e.Thm_PI_CoefExt_coord_baseChange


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
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : Type} [AddCommGroup W] [Module K W]
namespace CJ
theorem _root_.solution {ι : Type} [DecidableEq ι] (b : Module.Basis ι K L) (S : Submodule K W) (x : L ⊗[K] W) :
    x ∈ extS L S ↔ ∀ i, equivFinsuppOfBasisLeft b x i ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [PI.CoefExt.coord_baseChange, Finsupp.mapRange_apply]
    exact (equivFinsuppOfBasisLeft b y i).2
  · intro hc
    have hx' : x = (equivFinsuppOfBasisLeft b x).sum fun i n => b i ⊗ₜ n := by
      rw [← equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
    rw [hx', Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact ⟨b i ⊗ₜ ⟨equivFinsuppOfBasisLeft b x i, hc i⟩, by simp [LinearMap.baseChange_tmul]⟩
end CJ
