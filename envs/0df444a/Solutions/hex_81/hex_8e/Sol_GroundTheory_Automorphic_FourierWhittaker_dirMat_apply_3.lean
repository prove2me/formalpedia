-- Prove2me | solution 3 for GroundTheory.Automorphic.FourierWhittaker.dirMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:49.004221+00:00
-- url     : https://prove2.me/submissions/76d3b0f9-5953-439b-97c6-59bdc34a3519

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (k : ℕ) (p : Fin k × BIdx K) (a b : Fin n) :
    (dirMat k p : Matrix (Fin n) (Fin n) (mixedSpace K)) a b =
      if a.val = p.1.val ∧ b.val = k then latticeBasis K p.2 else 0 := by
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
  | (try unfold mixedSpace; try unfold a.val; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
