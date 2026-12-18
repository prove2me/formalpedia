-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36808
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:52.855642+00:00
-- url     : https://prove2.me/submissions/823325bb-05b1-42e6-9c0f-41e01fef3404

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_f0.hex_8e.Thm_OAI_UniversalTensorSquare_sg17714

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,7,7,6,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17714

end UniversalTensorSquare
end
end OAI
