-- Prove2me | solution 1 for Spinor.diagSubmodule_isMaximalTotallyIsotropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:38:53.386537+00:00
-- url     : https://prove2.me/submissions/0d4aca7b-43e2-475f-b0e2-6e2b9702b73d

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Theorems.hex_0b.hex_a0.Thm_Spinor_diagSubmodule_isTotallyIsotropic
import Theorems.hex_cc.hex_be.Thm_Spinor_wittIndex_prodNeg
import Theorems.hex_04.hex_4c.Thm_QuadraticForm_isMaximalTotallyIsotropic_of_finrank_eq_wittIndex


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    QuadraticForm.IsMaximalTotallyIsotropic ((Q.prod <| -Q) : QuadraticForm K (V × V))
      (diagSubmodule (K := K) (V := V)) := by
  apply QuadraticForm.isMaximalTotallyIsotropic_of_finrank_eq_wittIndex
    (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
  · exact diagSubmodule_isTotallyIsotropic (K := K) (V := V) Q
  · rw [wittIndex_prodNeg (K := K) (V := V) Q hQ, finrank_diagSubmodule]
end Spinor
