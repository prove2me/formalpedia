-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39153
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:17.465008+00:00
-- url     : https://prove2.me/submissions/e4c3556f-10cb-4676-b8f2-b8ad9d1394db

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_fb.hex_01.Thm_OAI_UniversalTensorSquare_sg15608
import Theorems.hex_37.hex_4f.Thm_OAI_UniversalTensorSquare_sg14236

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,7,7,7,5,4,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,3,3,2,2,1,1,1,1,1,1,1] [6,5,3,3,3,3,3,3,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg42 _root_.OAI.UniversalTensorSquare.sg15608
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14236

end UniversalTensorSquare
end
end OAI
