-- Prove2me | solution 2 for Spinor.evenSplitSpin_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:21:10.061062+00:00
-- url     : https://prove2.me/submissions/996c8089-e275-45bb-98c4-feefbed007a4

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
theorem solution (W : Submodule K V)
    (g : spinGroup (QuadraticForm.dualProd K W))
    (x : evenExteriorSubmodule (K := K) W) :
    g • x = evenSplitSpinRepresentation (K := K) W g x := by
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
