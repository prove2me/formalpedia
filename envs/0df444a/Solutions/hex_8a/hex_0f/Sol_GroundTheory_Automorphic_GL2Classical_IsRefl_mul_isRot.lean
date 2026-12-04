-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.IsRefl.mul_isRot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:03:34.563012+00:00
-- url     : https://prove2.me/submissions/a9941fb7-3fe9-4a9b-bf8d-4db094ec50a9

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_4d.hex_f8.Thm_GroundTheory_Automorphic_GL2Classical_IsRot_det_pos
import Theorems.hex_90.hex_52.Thm_GroundTheory_Automorphic_GL2Classical_IsRefl_det_neg
import Theorems.hex_c8.hex_de.Thm_GroundTheory_Automorphic_GL2Classical_kMat_mul
import Theorems.hex_ee.hex_c6.Thm_GroundTheory_Automorphic_GL2Classical_isRefl_of_det_neg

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
theorem _root_.solution {x y : archCompact ℚ 2} (hx : IsRot x) (hy : IsRefl y) : IsRefl (x * y) := by
  apply isRefl_of_det_neg
  rw [kMat_mul, map_mul, Units.val_mul]
  exact mul_neg_of_pos_of_neg hx.det_pos hy.det_neg
end IsRefl
end GroundTheory.Automorphic.GL2Classical
