-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.constantTermPar_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:34:31.61591+00:00
-- url     : https://prove2.me/submissions/da5644d4-4853-4c2a-97e9-3f6873c29645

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
theorem _root_.solution (φ : AdelicGLn.AdelicGL K n → ℂ)
    (g : AdelicGLn.AdelicGL K n) :
    constantTermPar S φ g =
      ∫ X, φ (parGL X * g) ∂(Measure.pi fun _ : PPos n S => boxMeasure K) :=
  setIntegral_box_eq _
end GroundTheory.Automorphic.AutomorphicForm
