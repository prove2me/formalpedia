-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.translateSpan_le_cuspForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:10.002478+00:00
-- url     : https://prove2.me/submissions/dd9455c0-ce4c-4e48-9196-6b616364e487

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Definitions.hex_92.hex_84.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCommute
import Definitions.hex_8f.hex_6e.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckePetersson
import Definitions.hex_69.hex_d6.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Theorems.hex_9c.hex_5d.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_rightTranslate_finEmb
import Theorems.hex_1a.hex_1a.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_cuspForms
import Theorems.hex_12.hex_f3.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_mem_cuspForms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Spherical
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    translateSpan (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) ≤ cuspForms ℚ 2 := by
  rw [translateSpan, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  have h := mem_cuspForms.1 (liftEquiv_mem_cuspForms f)
  exact ⟨h.1.rightTranslate_finEmb g, h.2.translate _⟩
end GroundTheory.Automorphic.GL2Classical
