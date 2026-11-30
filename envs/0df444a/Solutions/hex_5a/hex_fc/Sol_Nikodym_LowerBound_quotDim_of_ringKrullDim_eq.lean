-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_of_ringKrullDim_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:02:43.640228+00:00
-- url     : https://prove2.me/submissions/f814f2a8-168c-4f9e-b1c2-5e455166a6c9

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} {n : ℕ}
    (h : ringKrullDim (MvPolynomial (Fin d) K ⧸ I) = (n : WithBot ℕ∞)) : quotDim I = n := by
  rw [quotDim, h, ← WithBot.coe_natCast, WithBot.unbotD_coe, ENat.toNat_coe]
end Nikodym.LowerBound
