-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29232
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:59.585384+00:00
-- url     : https://prove2.me/submissions/1eb0335d-a8dd-484e-a646-de359b53cf61

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6e.hex_4b.Thm_OAI_UniversalTensorSquare_sg2228
import Theorems.hex_d3.hex_a1.Thm_OAI_UniversalTensorSquare_sg15533

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,4,3,3,3,2,2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2228 _root_.OAI.UniversalTensorSquare.sg15533

end UniversalTensorSquare
end
end OAI
