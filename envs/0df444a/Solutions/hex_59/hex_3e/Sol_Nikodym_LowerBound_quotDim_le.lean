-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:05.638181+00:00
-- url     : https://prove2.me/submissions/5bb1db52-da4e-4bd7-b75c-785d02c20031

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_fc.hex_58.Thm_Nikodym_LowerBound_ringKrullDim_quotient_le_natCast
import Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim
import Theorems.hex_70.hex_52.Thm_Nikodym_LowerBound_quotDim_top

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) : quotDim I ≤ d := by
  by_cases hI : I = ⊤
  · rw [hI, quotDim_top]
    exact Nat.zero_le d
  · have h := ringKrullDim_quotient_le_natCast I
    rw [← coe_quotDim I hI] at h
    exact_mod_cast h
end Nikodym.LowerBound
