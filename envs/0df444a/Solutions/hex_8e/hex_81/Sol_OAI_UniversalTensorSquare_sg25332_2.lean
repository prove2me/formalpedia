-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25332
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:42.941283+00:00
-- url     : https://prove2.me/submissions/eb3c4367-af69-4be1-af9d-f5223502508f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1e.hex_c7.Thm_OAI_UniversalTensorSquare_sg11737
import Theorems.hex_07.hex_d5.Thm_OAI_UniversalTensorSquare_sg6401

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,7,7,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11737 _root_.OAI.UniversalTensorSquare.sg6401

end UniversalTensorSquare
end
end OAI
