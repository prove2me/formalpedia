-- Prove2me | solution 3 for GroundTheory.Automorphic.finiteAdeleEval_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:41.319488+00:00
-- url     : https://prove2.me/submissions/ab535275-d014-4db2-b18a-c8e9279bd8bf

import Mathlib
import Definitions.hex_12.hex_33.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Lattice
import Definitions.hex_20.hex_d8.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Restricted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology Filter IsDedekindDomain NumberField
open scoped RestrictedProduct
noncomputable section
variable {K E : Type*} [Field K] [NumberField K] [CommRing E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι E)
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
theorem solution (v : HeightOneSpectrum (𝓞 K)) (a : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleEval K v a = a v := by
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
  | (try unfold finiteAdeleEval; first | rfl | simp_all | ring | omega | grind | aesop)
