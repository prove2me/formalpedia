-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25808
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:21.205552+00:00
-- url     : https://prove2.me/submissions/dda59290-8df1-40b8-912b-c10656842154

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_a8.hex_62.Thm_OAI_UniversalTensorSquare_sg7809
import Theorems.hex_66.hex_52.Thm_OAI_UniversalTensorSquare_sg8985

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,5,5,5,3,1,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [6,4,4,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7809
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8985

end UniversalTensorSquare
end
end OAI
