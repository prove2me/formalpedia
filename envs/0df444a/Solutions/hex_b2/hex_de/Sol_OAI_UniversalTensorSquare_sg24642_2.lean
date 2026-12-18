-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24642
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:21.21133+00:00
-- url     : https://prove2.me/submissions/0b6ea404-936e-4e1d-a57a-c50498bef19d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_a8.hex_62.Thm_OAI_UniversalTensorSquare_sg7809
import Theorems.hex_4d.hex_46.Thm_OAI_UniversalTensorSquare_sg8986

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,5,5,5,3,1,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [6,4,4,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7809
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8986

end UniversalTensorSquare
end
end OAI
