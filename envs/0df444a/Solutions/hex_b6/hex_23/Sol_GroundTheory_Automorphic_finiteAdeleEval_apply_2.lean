-- Prove2me | solution 2 for GroundTheory.Automorphic.finiteAdeleEval_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:25.063768+00:00
-- url     : https://prove2.me/submissions/8468bbae-22fc-4838-8031-26237336c665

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
  rfl
