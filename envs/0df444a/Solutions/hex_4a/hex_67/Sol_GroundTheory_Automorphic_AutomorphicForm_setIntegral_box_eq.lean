-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.setIntegral_box_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:27:35.358427+00:00
-- url     : https://prove2.me/submissions/40233ef0-8d56-44c9-9367-fe26dc026fba

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic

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
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (F : (ι → 𝔸[K]) → ℂ) :
    ∫ X in Set.univ.pi (fun _ : ι => GroundTheory.Global.fundamentalSet K), F X
        ∂(Measure.pi fun _ => GroundTheory.Global.adeleMeasure K) =
      ∫ X, F X ∂(Measure.pi fun _ : ι => boxMeasure K) := by
  rw [Measure.restrict_pi_pi]
end GroundTheory.Automorphic.AutomorphicForm
