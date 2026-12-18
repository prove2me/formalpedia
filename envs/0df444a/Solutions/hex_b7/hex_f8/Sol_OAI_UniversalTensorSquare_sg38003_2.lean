-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:39.174745+00:00
-- url     : https://prove2.me/submissions/782fad67-6f9e-44b7-9d98-54315dd6a386

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dd.Thm_OAI_UniversalTensorSquare_sg20712
import Theorems.hex_45.hex_c7.Thm_OAI_UniversalTensorSquare_sg16483

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,5,5,5,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20712 _root_.OAI.UniversalTensorSquare.sg16483

end UniversalTensorSquare
end
end OAI
