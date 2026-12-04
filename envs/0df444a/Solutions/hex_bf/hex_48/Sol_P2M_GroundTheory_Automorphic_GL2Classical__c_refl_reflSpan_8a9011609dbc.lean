-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical__c_refl_reflSpan_8a9011609dbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:36:46.906937+00:00
-- url     : https://prove2.me/submissions/5b0ac3c0-9485-4d89-b193-3b30b8134225

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_ab.hex_8e.Thm_GroundTheory_Automorphic_GL2Classical_IsRefl_mul_isRefl
import Theorems.hex_3b.hex_8e.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_mul_apply_8455bd8ed7d0
import Theorems.hex_12.hex_ef.Thm_GroundTheory_Automorphic_GL2Classical_reflSpan_induction
import Theorems.hex_cd.hex_b5.Thm_GroundTheory_Automorphic_GL2Classical_archCompactRepCusp_translateSpanCusp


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
theorem _root_.solution {y : archCompact ℚ 2} (hy : IsRefl y) {s : cuspForms ℚ 2} (hs : s ∈ reflSpan f) :
    σc y s ∈ translateSpanCusp f := by
  refine reflSpan_induction f (P := fun s => σc y s ∈ translateSpanCusp f)
    (by rw [map_zero]; exact zero_mem _) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha) (fun x hx t ht => ?_) hs
  rw [σc_mul_apply]
  obtain ⟨w, hw, h1, hK⟩ := IsRefl.mul_isRefl hy hx
  rw [archCompactRepCusp_translateSpanCusp f (y * x) hw h1 hK ht]
  exact Submodule.smul_mem _ _ ht
end GroundTheory.Automorphic.GL2Classical
