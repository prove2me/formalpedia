-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41927
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:22.802482+00:00
-- url     : https://prove2.me/submissions/e9bd2711-c2bc-40f9-ad7b-0b553608d4e8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_35.hex_f8.Thm_OAI_UniversalTensorSquare_sg18915
import Theorems.hex_43.hex_f5.Thm_OAI_UniversalTensorSquare_sg19916

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,7,6,3,3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18915 _root_.OAI.UniversalTensorSquare.sg19916

end UniversalTensorSquare
end
end OAI
