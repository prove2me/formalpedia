-- Prove2me | solution 1 for SquareMaximality.PaperStagedInputs.equality_iff_latticeSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:16:30.461169+00:00
-- url     : https://prove2.me/submissions/4bce0944-338d-47d0-a02b-c78d447120c3

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Theorems.hex_f6.hex_5a.Thm_SquareMaximality_StagedEqualityInputs_equality_iff_latticeSquare

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.PaperStagedInputs
namespace SquareMaximality.PaperStagedInputs
theorem _root_.solution
    (h : PaperStagedInputs)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n :=
  StagedEqualityInputs.equality_iff_latticeSquare
    h.toStagedEqualityInputs hn S hcard
end SquareMaximality.PaperStagedInputs
