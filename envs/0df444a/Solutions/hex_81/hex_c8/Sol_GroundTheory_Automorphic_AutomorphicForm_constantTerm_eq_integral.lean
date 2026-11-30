-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.constantTerm_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:34:29.633054+00:00
-- url     : https://prove2.me/submissions/a0a231e5-d6b1-4faa-8b9f-5a431305ef04

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Theorems.hex_4a.hex_67.Thm_GroundTheory_Automorphic_AutomorphicForm_setIntegral_box_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (r : ℕ) (φ : AdelicGLn.AdelicGL K n → ℂ)
    (g : AdelicGLn.AdelicGL K n) :
    constantTerm r φ g =
      ∫ X, φ (unipGL X * g) ∂(Measure.pi fun _ : UPos n r => boxMeasure K) :=
  setIntegral_box_eq _
end GroundTheory.Automorphic.AutomorphicForm
