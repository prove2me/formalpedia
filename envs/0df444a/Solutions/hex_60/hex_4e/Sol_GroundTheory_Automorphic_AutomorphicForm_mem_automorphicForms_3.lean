-- Prove2me | solution 3 for GroundTheory.Automorphic.AutomorphicForm.mem_automorphicForms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:33.031801+00:00
-- url     : https://prove2.me/submissions/303b4c5e-f0e7-4404-b5e1-58b8b1b2e4a8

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
theorem solution {φ : AdelicGLn.AdelicGL K n → ℂ} :
    φ ∈ automorphicForms K n ↔ IsAutomorphicForm φ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold automorphicForms; try unfold IsAutomorphicForm; first | tauto | simp_all | grind | aesop)
