-- Prove2me | solution 1 for Spinor.negativeChiral_zero_eq_oddExteriorSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:45.217526+00:00
-- url     : https://prove2.me/submissions/5d5a0711-1bbf-470d-b947-59189a269c80

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Theorems.hex_7b.hex_cb.Thm_Spinor_zero_evenOdd_one_eq_oddExteriorSubmodule

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type uR} [Field K]
variable {V : Type uM} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Submodule K V)
variable [Invertible (2 : K)]
omit [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution :
    negativeChiral (R := K) (M := W) (0 : QuadraticForm K W) =
      oddExteriorSubmodule (K := K) W := by
  ext x
  rw [mem_negativeChiral_iff, equivExterior_zero_symm_apply (K := K) (W := W) x]
  rw [zero_evenOdd_one_eq_oddExteriorSubmodule (K := K) (W := W)]
end Spinor
