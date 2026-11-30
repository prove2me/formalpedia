-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___apply_ad6675253a6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:44:06.220634+00:00
-- url     : https://prove2.me/submissions/8dd8c971-2f47-410d-b915-7ff9cc1d49dd

import Mathlib
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_cc.hex_16.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_LeftTranslate
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
import Theorems.hex_d5.hex_e2.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b



set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (X : (isExpLieAlgebra K n).lieSubalgebra) (φ : archSmooth K n)
    (g : AdelicGLn.AdelicGL K n) :
    (uAction (UniversalEnvelopingAlgebra.ι ℝ X) φ : AdelicGLn.AdelicGL K n → ℂ) g =
      (isExpLieAlgebra K n).rightDeriv ((isExpLieAlgebra K n).ofLie X) (archSlice φ g) 1 := by
  rw [coe_uAction]
  show ((isExpLieAlgebra K n).rightUAction (UniversalEnvelopingAlgebra.ι ℝ X) (sliceL g φ) :
    archGroup K n → ℂ) 1 = _
  rw [(isExpLieAlgebra K n).rightUAction_ι]
  rfl
end GroundTheory.Automorphic.AutomorphicForm
