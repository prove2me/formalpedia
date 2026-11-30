-- Prove2me | solution 1 for BN.Vvec_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:24:29.707582+00:00
-- url     : https://prove2.me/submissions/59465612-bea8-47e4-bd02-bd868fc66363

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Theorems.hex_21.hex_ce.Thm_P2M_BN___00_6cb26900b0d2


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution : Vvec t q 0 = a0 t q := by
  rw [Vvec, mulVec_single_one, col_apply, 𝒜_00]
end BN
