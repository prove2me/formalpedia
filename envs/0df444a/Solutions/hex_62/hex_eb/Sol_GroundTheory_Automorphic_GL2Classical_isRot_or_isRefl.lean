-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isRot_or_isRefl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:59.452423+00:00
-- url     : https://prove2.me/submissions/3f7ac7ce-82ed-448f-8de0-be1e42510a5e

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_38.hex_4f.Thm_GroundTheory_Automorphic_GL2Classical_exists_kGL_of_mem_archCompact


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
theorem _root_.solution (x : archCompact ℚ 2) : IsRot x ∨ IsRefl x := by
  obtain ⟨w, hw, h1, h | h⟩ := exists_kGL_of_mem_archCompact x
  · exact Or.inl ⟨w, hw, h1, h⟩
  · exact Or.inr ⟨w, hw, h1, h⟩
end GroundTheory.Automorphic.GL2Classical
