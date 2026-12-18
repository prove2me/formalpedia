-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36667
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:21.820492+00:00
-- url     : https://prove2.me/submissions/b9fa3566-7e79-4bc4-9e9e-6cad2dd0b38a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a0.hex_e3.Thm_OAI_UniversalTensorSquare_sg20377
import Theorems.hex_09.hex_75.Thm_OAI_UniversalTensorSquare_sg18286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,6,6,5,5,5,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20377 _root_.OAI.UniversalTensorSquare.sg18286

end UniversalTensorSquare
end
end OAI
