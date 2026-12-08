-- Prove2me | solution 3 for GroundTheory.Automorphic.IsExpLieAlgebra.listOp_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:39:40.007845+00:00
-- url     : https://prove2.me/submissions/8fc491d0-fc2a-4927-8ec6-e0f609bee5a6

import Mathlib
import Definitions.hex_18.hex_fd.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_Parametrix
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_d2.hex_be.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaarCoord
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
theorem solution (X : 𝔤) (L : List 𝔤) (v : E) :
    h.listOp π (X :: L) v = h.derivOp π X (h.listOp π L v) := by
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
  | (try unfold h.derivOp; try unfold h.listOp; first | rfl | ring | abel | norm_num | simp_all | grind)
