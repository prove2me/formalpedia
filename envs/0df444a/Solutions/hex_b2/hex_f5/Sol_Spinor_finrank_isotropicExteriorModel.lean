-- Prove2me | solution 1 for Spinor.finrank_isotropicExteriorModel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:01.174668+00:00
-- url     : https://prove2.me/submissions/ee41df8e-d9dc-41a8-92bb-d1d647e9b7d4

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_f4.hex_1a.Thm_ExteriorAlgebra_finrank_eq_two_pow
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot


attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def

set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (W : Submodule K V) :
    Module.finrank K (IsotropicExteriorModel (K := K) W) = 2 ^ Module.finrank K W := by
  simpa [IsotropicExteriorModel] using (ExteriorAlgebra.finrank_eq_two_pow (K := K) (M := W))
end Spinor
