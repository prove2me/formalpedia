-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.finRepCusp_weightSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:34.728699+00:00
-- url     : https://prove2.me/submissions/a28cdb6a-8ef8-4c0d-9c6c-e75471000337

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_81.hex_bd.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_pow_finRepCusp
import Theorems.hex_2c.hex_c1.Thm_GroundTheory_Automorphic_GL2Classical_weightSpan_map_mem
import Theorems.hex_57.hex_06.Thm_GroundTheory_Automorphic_GL2Classical_Rop_pow_mem
import Theorems.hex_5b.hex_1e.Thm_GroundTheory_Automorphic_GL2Classical_Lop_pow_mem
import Theorems.hex_b3.hex_62.Thm_GroundTheory_Automorphic_GL2Classical_finRepCusp_reflSpan
import Theorems.hex_a9.hex_4c.Thm_GroundTheory_Automorphic_GL2Classical_finRepCusp_mem_translateSpanCusp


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
theorem _root_.solution (g : FiniteAdelicGL ℚ 2) :
    ∀ v ∈ weightSpan f, finRepCusp ℚ 2 g v ∈ weightSpan f := by
  refine weightSpan_map_mem f (finRepCusp ℚ 2 g) fun i v hv => ?_
  rcases i with j | j
  · obtain ⟨t, ht, rfl⟩ := hv
    rw [← cuspOp_pow_finRepCusp]
    exact Rop_pow_mem f j (finRepCusp_mem_translateSpanCusp f g ht)
  · obtain ⟨s, hs, rfl⟩ := hv
    rw [← cuspOp_pow_finRepCusp]
    exact Lop_pow_mem f j (finRepCusp_reflSpan f g hs)
end GroundTheory.Automorphic.GL2Classical
