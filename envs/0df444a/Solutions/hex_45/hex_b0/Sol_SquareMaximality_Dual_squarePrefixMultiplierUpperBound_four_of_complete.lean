-- Prove2me | solution 1 for SquareMaximality.Dual.squarePrefixMultiplierUpperBound_four_of_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:16:54.407143+00:00
-- url     : https://prove2.me/submissions/5b121b4b-5175-441a-a6cc-b46fb7519c66

import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Theorems.hex_e7.hex_a8.Thm_SquareMaximality_Dual_squareBoundaryPrefixMultiplierOne
import Theorems.hex_6a.hex_d2.Thm_SquareMaximality_Dual_squarePrefixMultiplierUpperBound_four_of_local


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (hcomplete : SquareCompleteStepResistanceUpperBound) :
    SquarePrefixMultiplierUpperBound 4 :=
  squarePrefixMultiplierUpperBound_four_of_local
    squareBoundaryPrefixMultiplierOne hcomplete
end SquareMaximality.Dual
