-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30805
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:27.972345+00:00
-- url     : https://prove2.me/submissions/0db86baf-b112-4d4a-90b8-7f07f536e502

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_00.Thm_OAI_UniversalTensorSquare_sg11468
import Theorems.hex_f9.hex_6d.Thm_OAI_UniversalTensorSquare_sg6994

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,4,4,2,2,2,2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11468 _root_.OAI.UniversalTensorSquare.sg6994

end UniversalTensorSquare
end
end OAI
