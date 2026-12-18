-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36384
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:56.699889+00:00
-- url     : https://prove2.me/submissions/fc5339de-dccd-406e-91fa-d26b013f1184

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_2a.hex_98.Thm_OAI_UniversalTensorSquare_sg17466

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,6,6,6,6,5,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17466

end UniversalTensorSquare
end
end OAI
