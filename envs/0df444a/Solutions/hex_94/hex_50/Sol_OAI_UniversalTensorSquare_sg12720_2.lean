-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12720
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:33.487802+00:00
-- url     : https://prove2.me/submissions/67cff91c-9e1c-4c6d-9f09-c0dc74f6c641

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_d8.hex_6e.Thm_OAI_UniversalTensorSquare_sg6197

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,3,2,2,2,2,2,1] [5,5,5,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg6197

end UniversalTensorSquare
end
end OAI
