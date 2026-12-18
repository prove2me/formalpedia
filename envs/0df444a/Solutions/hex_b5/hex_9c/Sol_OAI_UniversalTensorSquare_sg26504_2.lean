-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26504
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:13.38433+00:00
-- url     : https://prove2.me/submissions/9c0791f5-9587-4e1d-9b41-a469b685dfbd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg8867
import Theorems.hex_bf.hex_e9.Thm_OAI_UniversalTensorSquare_sg9099

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,6,3,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8867 _root_.OAI.UniversalTensorSquare.sg9099

end UniversalTensorSquare
end
end OAI
