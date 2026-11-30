-- Prove2me | solution 1 for Nikodym.LowerBound.gridIdeal_pow_le_pointIdeal_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:44:13.483751+00:00
-- url     : https://prove2.me/submissions/375918d6-a3c9-496f-a4e1-a7ee92aff98c

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_40.hex_d5.Thm_Nikodym_LowerBound_gridIdeal_le_pointIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → F) (r : ℕ) :
    gridIdeal (fun _ ↦ gridPoly F K) ^ r ≤ pointIdeal (fun i ↦ algebraMap F K (x i)) ^ r :=
  Ideal.pow_right_mono (gridIdeal_le_pointIdeal x) r
end Nikodym.LowerBound
