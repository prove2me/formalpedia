-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9742
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:56.096994+00:00
-- url     : https://prove2.me/submissions/37ba6ae8-2023-42bf-84b9-6a662c00988a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_ae.Thm_OAI_UniversalTensorSquare_sg1377
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,5,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1377 _root_.OAI.UniversalTensorSquare.sg1330

end UniversalTensorSquare
end
end OAI
