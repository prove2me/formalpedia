-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38276
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:10.507897+00:00
-- url     : https://prove2.me/submissions/8c9ab917-fbd7-4ecc-9663-590165b14ea5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_23.hex_43.Thm_OAI_UniversalTensorSquare_sg475
import Theorems.hex_8b.hex_92.Thm_OAI_UniversalTensorSquare_sg15610
import Theorems.hex_ac.hex_8c.Thm_OAI_UniversalTensorSquare_sg11219

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,6,6,3,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [6,6,5,4,4,4,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg475 _root_.OAI.UniversalTensorSquare.sg15610
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11219

end UniversalTensorSquare
end
end OAI
