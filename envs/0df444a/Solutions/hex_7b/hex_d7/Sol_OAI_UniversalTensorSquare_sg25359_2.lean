-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25359
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:43.035687+00:00
-- url     : https://prove2.me/submissions/5f0a441c-f397-41fd-9eb0-64fe8c4990ae

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_17.hex_ba.Thm_OAI_UniversalTensorSquare_sg12619
import Theorems.hex_1a.hex_5c.Thm_OAI_UniversalTensorSquare_sg5579

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,8,6,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12619 _root_.OAI.UniversalTensorSquare.sg5579

end UniversalTensorSquare
end
end OAI
