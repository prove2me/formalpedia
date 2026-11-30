-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archMat_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:03:51.968944+00:00
-- url     : https://prove2.me/submissions/cf6b6d65-a04d-4a3f-a45c-034235b64c7c

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Theorems.hex_bd.hex_fe.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archMat_apply
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (d : Fin n → 𝔸[K]) :
    (archMat K n (Matrix.diagonal d) : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) =
      Matrix.diagonal fun i => InfiniteAdeleRing.ringEquiv_mixedSpace K (d i).1 := by
  refine Matrix.ext fun i j => ?_
  rw [archMat_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rfl
  · exact map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace K)
end GroundTheory.Automorphic.CuspidalSpectrum
