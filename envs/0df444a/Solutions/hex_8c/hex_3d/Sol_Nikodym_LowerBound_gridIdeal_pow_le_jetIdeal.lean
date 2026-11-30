-- Prove2me | solution 1 for Nikodym.LowerBound.gridIdeal_pow_le_jetIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:45:22.418465+00:00
-- url     : https://prove2.me/submissions/85ffaa39-3afd-4081-96ac-5434ecfe9fb5

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Theorems.hex_77.hex_ee.Thm_Nikodym_LowerBound_gridIdeal_pow_le_pointIdeal_pow
import Theorems.hex_ff.hex_d9.Thm_Nikodym_LowerBound_pointIdeal_pow_le_jetIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → F) :
    gridIdeal (fun _ ↦ gridPoly F K) ^ r ≤ jetIdeal I (liftPt x) r :=
  (gridIdeal_pow_le_pointIdeal_pow x r).trans (pointIdeal_pow_le_jetIdeal I (liftPt x) r)
end Nikodym.LowerBound
