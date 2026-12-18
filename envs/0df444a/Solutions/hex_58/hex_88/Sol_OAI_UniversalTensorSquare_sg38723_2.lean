-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38723
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:40.562078+00:00
-- url     : https://prove2.me/submissions/15f4350b-9b85-4fdf-8a41-3a5d1b979e9c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640
import Theorems.hex_bb.hex_7a.Thm_OAI_UniversalTensorSquare_sg16718

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,7,4,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20640 _root_.OAI.UniversalTensorSquare.sg16718

end UniversalTensorSquare
end
end OAI
