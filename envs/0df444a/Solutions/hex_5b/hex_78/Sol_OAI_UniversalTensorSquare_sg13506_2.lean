-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13506
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:55.190397+00:00
-- url     : https://prove2.me/submissions/157e00de-1070-4a93-88ad-86128487d023

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_4d.hex_37.Thm_OAI_UniversalTensorSquare_sg6919

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,3,2,2,2,2,2,1] [5,5,5,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg6919

end UniversalTensorSquare
end
end OAI
