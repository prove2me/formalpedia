-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38034
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:50.972665+00:00
-- url     : https://prove2.me/submissions/a7370e34-7c7b-4fa0-a8a2-65f246ef01b6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_62.hex_fc.Thm_OAI_UniversalTensorSquare_sg19618
import Theorems.hex_c7.hex_6f.Thm_OAI_UniversalTensorSquare_sg19450

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,6,5,5,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19618 _root_.OAI.UniversalTensorSquare.sg19450

end UniversalTensorSquare
end
end OAI
