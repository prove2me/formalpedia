-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Lop_Rop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:40:52.262695+00:00
-- url     : https://prove2.me/submissions/05e13c6c-48c0-4b91-ba5a-36d10e4ebc09

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_fd.hex_30.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_lie
import Theorems.hex_aa.hex_9e.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_smul
import Theorems.hex_63.hex_9c.Thm_GroundTheory_Automorphic_GL2Classical_lower_raise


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
theorem _root_.solution : Lop * Rop - Rop * Lop = (4 * I) • Jop := by
  rw [← cuspOp_lie, lower_raise, cuspOp_smul]
end GroundTheory.Automorphic.GL2Classical
