-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31379
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:03.834061+00:00
-- url     : https://prove2.me/submissions/a6a15c6b-491e-434c-8547-9f4988670019

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_04.hex_85.Thm_OAI_UniversalTensorSquare_sg718
import Theorems.hex_4c.hex_6d.Thm_OAI_UniversalTensorSquare_sg11498

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,6,4,3,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,3,2,1,1,1,1,1,1] [11,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg718
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11498

end UniversalTensorSquare
end
end OAI
