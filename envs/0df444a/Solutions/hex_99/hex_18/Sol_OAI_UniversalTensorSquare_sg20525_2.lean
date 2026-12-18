-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20525
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:30.828165+00:00
-- url     : https://prove2.me/submissions/b4ab3624-c6c6-4da9-b2e1-cb4d78e39574

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_fe.Thm_OAI_UniversalTensorSquare_sg4834
import Theorems.hex_b4.hex_4d.Thm_OAI_UniversalTensorSquare_sg2708

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [4,4,4,4,4,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4834 _root_.OAI.UniversalTensorSquare.sg2708

end UniversalTensorSquare
end
end OAI
