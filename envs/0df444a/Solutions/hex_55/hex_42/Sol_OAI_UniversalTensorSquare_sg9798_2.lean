-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9798
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:58:56.486175+00:00
-- url     : https://prove2.me/submissions/67161fd4-d0fe-4d7c-aa22-aef3a3882b22

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_24.hex_15.Thm_OAI_UniversalTensorSquare_sg1382
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,4,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1382 _root_.OAI.UniversalTensorSquare.sg1330

end UniversalTensorSquare
end
end OAI
