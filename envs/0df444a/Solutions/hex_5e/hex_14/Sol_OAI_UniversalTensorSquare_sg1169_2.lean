-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1169
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:31.475223+00:00
-- url     : https://prove2.me/submissions/6cdc20a7-8bdb-4363-86c4-f24256eb23f0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1,1,1] [6,5] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg36 _root_.OAI.UniversalTensorSquare.sg92

end UniversalTensorSquare
end
end OAI
