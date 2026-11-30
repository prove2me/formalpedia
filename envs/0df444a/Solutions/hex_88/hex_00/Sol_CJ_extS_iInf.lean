-- Prove2me | solution 1 for CJ.extS_iInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:39:40.792019+00:00
-- url     : https://prove2.me/submissions/753201b7-0271-4a25-a0c1-50622dac347c

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_b9.hex_17.Thm_CJ_mem_extS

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
theorem _root_.solution {J : Type} (S : J → Submodule K W) : extS L (⨅ j, S j) = ⨅ j, extS L (S j) := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  ext x
  simp only [Submodule.mem_iInf, mem_extS b]
  exact forall_comm
end CJ
