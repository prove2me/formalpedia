-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33101
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:29.626924+00:00
-- url     : https://prove2.me/submissions/0f801777-ba47-4638-9cc2-84e582f169fd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_dd.hex_b2.Thm_OAI_UniversalTensorSquare_sg19723

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,8,7,3,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18910 _root_.OAI.UniversalTensorSquare.sg19723

end UniversalTensorSquare
end
end OAI
