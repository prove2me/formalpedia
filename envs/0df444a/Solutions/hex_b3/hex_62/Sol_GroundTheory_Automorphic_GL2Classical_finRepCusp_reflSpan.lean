-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.finRepCusp_reflSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:24:38.44406+00:00
-- url     : https://prove2.me/submissions/fd468bfc-0754-4963-ab6b-34191cc7a10b

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_80.hex_3d.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_finRepCusp_e1420dff21c9
import Theorems.hex_12.hex_ef.Thm_GroundTheory_Automorphic_GL2Classical_reflSpan_induction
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
theorem _root_.solution (g : FiniteAdelicGL ℚ 2) {s : cuspForms ℚ 2} (hs : s ∈ reflSpan f) :
    finRepCusp ℚ 2 g s ∈ reflSpan f := by
  refine reflSpan_induction f (P := fun s => finRepCusp ℚ 2 g s ∈ reflSpan f)
    (by rw [map_zero]; exact zero_mem _) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha) (fun y hy t ht => ?_) hs
  rw [← σc_finRepCusp]
  exact Submodule.subset_span ⟨y, hy, _, finRepCusp_mem_translateSpanCusp f g ht, rfl⟩
end GroundTheory.Automorphic.GL2Classical
