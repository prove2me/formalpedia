-- Prove2me | solution 1 for SquareMaximality.StagedEqualityInputs.squareMaximality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:15:10.551315+00:00
-- url     : https://prove2.me/submissions/5452bde9-2ff6-4c8c-90e3-465e4966f42c

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Theorems.hex_f8.hex_c3.Thm_SquareMaximality_StagedEqualityInputs_toEqualityInputs
import Theorems.hex_6f.hex_b0.Thm_SquareMaximality_squareMaximality_of_inputs


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.StagedEqualityInputs
variable {κ : ℝ}
namespace SquareMaximality.StagedEqualityInputs
theorem _root_.solution
    (h : StagedEqualityInputs κ)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n :=
  squareMaximality_of_inputs
    (EqualityInputs.toMaximalityInputs (StagedEqualityInputs.toEqualityInputs h)) hn S hcard
end SquareMaximality.StagedEqualityInputs
