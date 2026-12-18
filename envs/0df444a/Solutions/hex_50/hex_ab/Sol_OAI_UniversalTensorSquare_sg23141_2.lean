-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23141
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:10.997837+00:00
-- url     : https://prove2.me/submissions/8fb010b1-21fe-40b2-b7a5-f7578af8d1a5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_a1.Thm_OAI_UniversalTensorSquare_sg14307
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_21.hex_91.Thm_OAI_UniversalTensorSquare_sg564

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,6,3,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,6,3,2,2,2,2,2,2,1,1] [8,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14307 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg564

end UniversalTensorSquare
end
end OAI
