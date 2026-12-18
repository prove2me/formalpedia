-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26583
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:56.748137+00:00
-- url     : https://prove2.me/submissions/e2209570-16b0-4295-acf6-56804166db2e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_c4.hex_b1.Thm_OAI_UniversalTensorSquare_sg5276
import Theorems.hex_7c.hex_1d.Thm_OAI_UniversalTensorSquare_sg9673

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,3,3,3,3,2,2,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [8,5,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5276
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9673

end UniversalTensorSquare
end
end OAI
