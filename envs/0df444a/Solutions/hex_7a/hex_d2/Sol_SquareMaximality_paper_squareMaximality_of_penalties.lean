-- Prove2me | solution 1 for SquareMaximality.paper_squareMaximality_of_penalties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:33.623617+00:00
-- url     : https://prove2.me/submissions/f35a0132-5eae-4136-8d2b-cd941db510bd

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Theorems.hex_6f.hex_b0.Thm_SquareMaximality_squareMaximality_of_inputs

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    (inputs : MaximalityInputs squareLatticeEntropy)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n :=
  squareMaximality_of_inputs inputs hn S hcard
end SquareMaximality
