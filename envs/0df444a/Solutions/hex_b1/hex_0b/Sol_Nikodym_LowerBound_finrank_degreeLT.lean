-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_degreeLT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:45.07429+00:00
-- url     : https://prove2.me/submissions/bccd8b5c-6739-4844-9637-cf6bf1eba0bd

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (n : ℕ) : Module.finrank K (Polynomial.degreeLT K n) = n := by
  rw [(Polynomial.degreeLTEquiv K n).finrank_eq, Module.finrank_fin_fun]
end Nikodym.LowerBound
