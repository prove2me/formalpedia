-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.IsRefl.det_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:15:18.689561+00:00
-- url     : https://prove2.me/submissions/b4da5e6e-aa90-4f2b-b519-8bd218f1cc6c

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_c3.hex_35.Thm_GroundTheory_Automorphic_GL2Classical_det_kGL_pos
import Theorems.hex_a1.hex_2f.Thm_GroundTheory_Automorphic_GL2Classical_det_toReal_epsilon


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
theorem _root_.solution {x : archCompact ℚ 2} (hx : IsRefl x) : (kMat x).det.val < 0 := by
  obtain ⟨w, hw, -, h⟩ := hx
  rw [h, map_mul, Units.val_mul, det_toReal_epsilon]
  have := det_kGL_pos w hw
  linarith
end IsRefl
end GroundTheory.Automorphic.GL2Classical
