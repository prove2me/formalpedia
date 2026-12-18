-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29793
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:27.20118+00:00
-- url     : https://prove2.me/submissions/60ff12cd-8e04-47b1-aec1-afa7e4d48e37

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_39.hex_40.Thm_OAI_UniversalTensorSquare_sg8535
import Theorems.hex_fe.hex_36.Thm_OAI_UniversalTensorSquare_sg10131

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,3,3,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8535 _root_.OAI.UniversalTensorSquare.sg10131

end UniversalTensorSquare
end
end OAI
