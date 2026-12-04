-- Prove2me | solution 1 for Formalism.MainNotions.Pk.vanishing_above_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:41.035338+00:00
-- url     : https://prove2.me/submissions/12010804-b8ea-4f2c-a98b-df83dbd4ce38

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Theorems.hex_2c.hex_3f.Thm_Formalism_MainNotions_J_gains_losses_eq_defined


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.Pk
theorem _root_.solution : DIV.Ev Fm fun x _ i => LocalQuadraticParts.ZeroGainAbove (Fm.L x i) := by
  unfold DIV.Ev
  refine ⟨0, fun x _ hx i => J.gains_losses_eq_defined (Fm.Gx x i) Fm.GK _ _ (Fm.fills x hx i) (Fm.ex x hx i).err.edef⟩
end Formalism.MainNotions.Pk
