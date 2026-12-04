-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.IsRefl.mul_isRefl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:03:35.223575+00:00
-- url     : https://prove2.me/submissions/2f5b4747-2320-404e-ac5a-1b0ffd682759

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_90.hex_52.Thm_GroundTheory_Automorphic_GL2Classical_IsRefl_det_neg
import Theorems.hex_c8.hex_de.Thm_GroundTheory_Automorphic_GL2Classical_kMat_mul
import Theorems.hex_cb.hex_12.Thm_GroundTheory_Automorphic_GL2Classical_isRot_of_det_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic.GL2Classical
namespace IsRefl
theorem _root_.solution {x y : archCompact ℚ 2} (hx : IsRefl x) (hy : IsRefl y) : IsRot (x * y) := by
  apply isRot_of_det_pos
  rw [kMat_mul, map_mul, Units.val_mul]
  exact mul_pos_of_neg_of_neg hx.det_neg hy.det_neg
end IsRefl
end GroundTheory.Automorphic.GL2Classical
