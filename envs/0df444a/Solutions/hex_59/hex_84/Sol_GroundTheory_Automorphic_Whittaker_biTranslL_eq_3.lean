-- Prove2me | solution 3 for GroundTheory.Automorphic.Whittaker.biTranslL_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:27.704674+00:00
-- url     : https://prove2.me/submissions/c312e53b-470d-4c30-8af8-a702b028f880

import Mathlib
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Set Filter Topology MeasureTheory
variable {X : Type*} [TopologicalSpace X]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution (a b : G) (f : locallyConstantCompactSupport G ℂ ℂ) :
    biTranslL a b f = ltransL a (rtransL b f) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold biTranslL; try unfold ltransL; try unfold rtransL; first | rfl | ring | abel | norm_num | simp_all | grind)
