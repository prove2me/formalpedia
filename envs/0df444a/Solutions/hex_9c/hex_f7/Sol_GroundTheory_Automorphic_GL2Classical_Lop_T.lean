-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Lop_T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:15.218504+00:00
-- url     : https://prove2.me/submissions/dff4e73e-5a4e-48f6-8542-5f5dadc11900

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_7e.hex_60.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_translateSpanCusp
import Theorems.hex_30.hex_b6.Thm_GroundTheory_Automorphic_GL2Classical_holCoeff_lowerMat
import Theorems.hex_1f.hex_83.Thm_GroundTheory_Automorphic_GL2Classical_weightChar_lowerMat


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
theorem _root_.solution {t : cuspForms ℚ 2} (ht : t ∈ translateSpanCusp f) : Lop t = 0 := by
  rw [cuspOp_translateSpanCusp f holCoeff_lowerMat ht, weightChar_lowerMat, zero_smul]
end GroundTheory.Automorphic.GL2Classical
