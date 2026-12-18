-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41758
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:39.666275+00:00
-- url     : https://prove2.me/submissions/7d122a34-11ca-4365-8d53-3f1e3880df76

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_8d.hex_e3.Thm_OAI_UniversalTensorSquare_sg17720

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,7,7,6,4,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17720

end UniversalTensorSquare
end
end OAI
