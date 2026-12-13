-- Prove2me | solution 2 for GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:59.356823+00:00
-- url     : https://prove2.me/submissions/a60ebac4-8431-4c2f-b615-31b472449366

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
theorem solution (hH : IsUnit H.det)
    (g : unitaryPoints K E H (FiniteAdeleRing (𝓞 K) K)) (v : HeightOneSpectrum (𝓞 K)) :
    finiteAdeleUnitaryEquiv H b hH g v = unitaryMap K E H (finiteAdeleEval K v) g := by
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
  | (try unfold finiteAdeleUnitaryEquiv; try unfold unitaryMap; try unfold finiteAdeleEval; first | rfl | simp_all | ring | omega | grind | aesop)
