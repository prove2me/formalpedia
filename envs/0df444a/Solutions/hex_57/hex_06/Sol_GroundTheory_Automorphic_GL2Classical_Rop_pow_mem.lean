-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Rop_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:59.084347+00:00
-- url     : https://prove2.me/submissions/5d7e0dae-9fed-4f55-9d64-9040a145df6f

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_2c.hex_e4.Thm_GroundTheory_Automorphic_GL2Classical_mem_weightSpan_of_mem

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
theorem _root_.solution (j : ℕ) {t : cuspForms ℚ 2} (ht : t ∈ translateSpanCusp f) : (Rop ^ j) t ∈ weightSpan f :=
  mem_weightSpan_of_mem f (i := Sum.inl j) ⟨t, ht, rfl⟩
end GroundTheory.Automorphic.GL2Classical
