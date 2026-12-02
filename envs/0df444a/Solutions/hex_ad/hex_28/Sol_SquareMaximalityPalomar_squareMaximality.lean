-- Prove2me | solution 1 for SquareMaximalityPalomar.squareMaximality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:29:50.93935+00:00
-- url     : https://prove2.me/submissions/10d4d4fe-3d07-4417-85d2-4e01e7904a0e

import Definitions.hex_c3.hex_93.Def_SquareMaximalityPalomar_Public
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Definitions.hex_6e.hex_6d.Def_SquareMaximality_Solution
import Theorems.hex_32.hex_96.Thm_SquareMaximality_PaperStagedInputs_squareMaximality
import Theorems.hex_95.hex_c9.Thm_SquareMaximality_StagedEqualityInputs_squareMaximality
import Theorems.hex_a2.hex_01.Thm_SquareMaximality_squareMaximality


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximalityPalomar
namespace SquareMaximalityPalomar
theorem _root_.solution
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n := by
  change SquareMaximality.tau S ≤ SquareMaximality.tauRect n n
  exact SquareMaximality.squareMaximality hn S hcard
end SquareMaximalityPalomar
