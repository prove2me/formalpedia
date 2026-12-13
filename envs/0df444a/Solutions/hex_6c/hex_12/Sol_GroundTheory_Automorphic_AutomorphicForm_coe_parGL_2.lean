-- Prove2me | solution 2 for GroundTheory.Automorphic.AutomorphicForm.coe_parGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:32.017103+00:00
-- url     : https://prove2.me/submissions/eca15f40-7e9b-4c2b-9650-3b7fd021d9c0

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
variable {n : ℕ} {S : Finset ℕ} {R : Type*} [CommRing R]
theorem solution (X : PPos n S → R) :
    ((parGL X : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = parMatrix X := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold parMatrix; first | rfl | simp_all | ring | omega | grind | aesop)
