-- Prove2me | solution 1 for SquareMaximalityPalomar.equality_iff_latticeSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:29:34.450604+00:00
-- url     : https://prove2.me/submissions/d6e6364b-dd87-4304-8ab8-20bf089bdf9c

import Definitions.hex_c3.hex_93.Def_SquareMaximalityPalomar_Public
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Definitions.hex_6e.hex_6d.Def_SquareMaximality_Solution
import Theorems.hex_8c.hex_4e.Thm_SquareMaximality_PaperStagedInputs_equality_iff_latticeSquare
import Theorems.hex_f6.hex_5a.Thm_SquareMaximality_StagedEqualityInputs_equality_iff_latticeSquare
import Theorems.hex_42.hex_a1.Thm_SquareMaximality_equality_iff_latticeSquare


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximalityPalomar
namespace SquareMaximalityPalomar
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by
  change SquareMaximality.tau S = SquareMaximality.tauRect n n ↔
    SquareMaximality.IsLatticeSquare S n
  exact SquareMaximality.equality_iff_latticeSquare hn S hcard
end SquareMaximalityPalomar
