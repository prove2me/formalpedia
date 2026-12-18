-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12165
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:04.364346+00:00
-- url     : https://prove2.me/submissions/8c6426ed-520f-4903-b566-d9f6ec698a04

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_a0.Thm_OAI_UniversalTensorSquare_sg814
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg2555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,6,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg814 _root_.OAI.UniversalTensorSquare.sg2555

end UniversalTensorSquare
end
end OAI
