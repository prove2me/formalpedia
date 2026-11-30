-- Prove2me | solution 1 for Nikodym.LowerBound.lineIdeal_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:15:40.51805+00:00
-- url     : https://prove2.me/submissions/bc6bb035-b65d-4339-be24-25ca1c8edd3c

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → K) : (lineIdeal b v).IsPrime :=
  RingHom.ker_isPrime (lineRes b v)
end Nikodym.LowerBound
