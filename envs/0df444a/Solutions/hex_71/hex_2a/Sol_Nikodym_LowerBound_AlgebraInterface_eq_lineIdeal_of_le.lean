-- Prove2me | solution 1 for Nikodym.LowerBound.AlgebraInterface.eq_lineIdeal_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:27:22.636878+00:00
-- url     : https://prove2.me/submissions/c44e83ad-f0f8-4ca8-9f3d-0ecd2eb50f09

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_f0.hex_21.Thm_Nikodym_LowerBound_eq_lineIdeal_of_le_of_quotDim_le_one

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.AlgebraInterface
variable (K)
variable {K}
namespace Nikodym.LowerBound.AlgebraInterface
theorem _root_.solution (_ : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I.IsPrime) (hdim : quotDim I ≤ 1) {b v : Fin d → K} (hv : v ≠ 0)
    (hle : I ≤ lineIdeal b v) : I = lineIdeal b v :=
  haveI := hI
  eq_lineIdeal_of_le_of_quotDim_le_one hdim hv hle
end Nikodym.LowerBound.AlgebraInterface
