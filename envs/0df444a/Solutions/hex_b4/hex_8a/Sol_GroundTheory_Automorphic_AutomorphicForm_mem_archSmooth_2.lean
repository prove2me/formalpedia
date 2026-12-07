-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.mem_archSmooth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:06.519627+00:00
-- url     : https://prove2.me/submissions/85cd5664-4bad-4bd7-a62e-578d32d8798e

import Mathlib
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_cc.hex_16.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_LeftTranslate
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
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
theorem solution {φ : AdelicGLn.AdelicGL K n → ℂ} : φ ∈ archSmooth K n ↔ IsArchSmooth φ := by 
  exact Iff.rfl
