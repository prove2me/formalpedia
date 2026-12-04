-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.liftCusp_mem_weightSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:39.419097+00:00
-- url     : https://prove2.me/submissions/e687ff5e-af44-426a-b8f2-00145a238d47

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_57.hex_06.Thm_GroundTheory_Automorphic_GL2Classical_Rop_pow_mem
import Theorems.hex_c3.hex_0e.Thm_GroundTheory_Automorphic_GL2Classical_liftCusp_mem_translateSpanCusp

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
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : liftCusp f ∈ weightSpan f := by
  have := Rop_pow_mem f 0 (liftCusp_mem_translateSpanCusp f)
  rwa [pow_zero, Module.End.one_apply] at this
end GroundTheory.Automorphic.GL2Classical
