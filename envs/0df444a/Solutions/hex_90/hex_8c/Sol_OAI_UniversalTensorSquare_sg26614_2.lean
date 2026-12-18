-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26614
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:30.936145+00:00
-- url     : https://prove2.me/submissions/7829cc54-db14-4d01-91f2-c2586d101b18

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_9c.hex_4e.Thm_OAI_UniversalTensorSquare_sg5420
import Theorems.hex_fe.hex_c4.Thm_OAI_UniversalTensorSquare_sg9219

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,3,3,3,3,2,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [5,4,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5420
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9219

end UniversalTensorSquare
end
end OAI
