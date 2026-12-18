-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23412
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:28.754417+00:00
-- url     : https://prove2.me/submissions/5be16cf4-6ebc-4e83-927d-424ce40b29cf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_1b.hex_93.Thm_OAI_UniversalTensorSquare_sg12910
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,3,3,3,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,8,3,3,2,2,2,2,2,1,1] [9,7,2,2,2,2,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg295 _root_.OAI.UniversalTensorSquare.sg12910
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
