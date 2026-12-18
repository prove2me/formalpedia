-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22067
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:18.880675+00:00
-- url     : https://prove2.me/submissions/ece80792-1ce9-411d-8002-e3de64770adb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_ff.hex_0f.Thm_OAI_UniversalTensorSquare_sg7320

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,5,5,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7320

end UniversalTensorSquare
end
end OAI
