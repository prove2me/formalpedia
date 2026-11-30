-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.mem_automorphicForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:58.122186+00:00
-- url     : https://prove2.me/submissions/5c65e12f-64be-4717-9c03-5d199506af47

import Mathlib
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} :
    φ ∈ automorphicForms K n ↔ IsAutomorphicForm φ :=
  Iff.rfl
end GroundTheory.Automorphic.AutomorphicForm
