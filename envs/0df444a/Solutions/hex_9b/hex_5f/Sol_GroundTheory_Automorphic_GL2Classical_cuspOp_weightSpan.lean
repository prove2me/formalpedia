-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.cuspOp_weightSpan
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:33:46.179865+00:00
-- url     : https://prove2.me/submissions/3b2d168d-225f-497e-87ef-68eda948dfa2

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_5c.hex_f0.Thm_GroundTheory_Automorphic_GL2Classical_Jop_weightSpan
import Theorems.hex_7f.hex_31.Thm_GroundTheory_Automorphic_GL2Classical_Lop_weightSpan
import Theorems.hex_0f.hex_40.Thm_GroundTheory_Automorphic_GL2Classical_Rop_weightSpan
import Theorems.hex_00.hex_ff.Thm_GroundTheory_Automorphic_GL2Classical_Zop_weightSpan
import Theorems.hex_0d.hex_40.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_eq_combo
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
theorem solution (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ v ∈ weightSpan f, cuspOp B v ∈ weightSpan f := by
  intro v hv
  rw [cuspOp_eq_combo]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ ?_
  · exact Rop_weightSpan f v hv
  · exact Lop_weightSpan f v hv
  · exact Jop_weightSpan f v hv
  · exact Zop_weightSpan f v hv
