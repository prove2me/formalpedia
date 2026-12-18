-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25994
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:15.603897+00:00
-- url     : https://prove2.me/submissions/3026ebde-592b-485a-a305-3beb507af3a4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_46.hex_17.Thm_OAI_UniversalTensorSquare_sg6735
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_72.hex_f7.Thm_OAI_UniversalTensorSquare_sg5533

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,4,4,3,3,2,2,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1,1,1] [7,6,4,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6735 _root_.OAI.UniversalTensorSquare.sg23
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5533

end UniversalTensorSquare
end
end OAI
