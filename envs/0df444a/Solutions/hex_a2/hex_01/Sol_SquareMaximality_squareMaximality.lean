-- Prove2me | solution 1 for SquareMaximality.squareMaximality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:28:08.193888+00:00
-- url     : https://prove2.me/submissions/cc75abad-9a33-450e-b170-34a616d8fbb8

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Theorems.hex_be.hex_b5.Thm_SquareMaximality_paper_squareMaximality


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE
namespace SquareMaximality
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n :=
  paper_squareMaximality hn S hcard
end SquareMaximality
