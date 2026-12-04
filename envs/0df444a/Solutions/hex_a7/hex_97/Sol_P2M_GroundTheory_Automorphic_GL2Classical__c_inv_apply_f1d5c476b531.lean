-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical__c_inv_apply_f1d5c476b531
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:08.897582+00:00
-- url     : https://prove2.me/submissions/b85ee4e1-ec13-4bda-9c47-38b90ea697e8

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_3b.hex_8e.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_mul_apply_8455bd8ed7d0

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
theorem _root_.solution (y : archCompact ℚ 2) (ψ : cuspForms ℚ 2) : σc y⁻¹ (σc y ψ) = ψ := by
  rw [σc_mul_apply, inv_mul_cancel, σc, map_one, Module.End.one_apply]
end GroundTheory.Automorphic.GL2Classical
