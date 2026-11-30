-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:53:11.753184+00:00
-- url     : https://prove2.me/submissions/590971a8-0fab-46fe-8767-b930dde379c5

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution : quotDim (⊤ : Ideal (MvPolynomial (Fin d) K)) = 0 := by
  haveI : Subsingleton (MvPolynomial (Fin d) K ⧸ (⊤ : Ideal (MvPolynomial (Fin d) K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  rw [quotDim, ringKrullDim_eq_bot_of_subsingleton, WithBot.unbotD_bot, ENat.toNat_zero]
end Nikodym.LowerBound
