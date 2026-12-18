-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7649
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:22.93238+00:00
-- url     : https://prove2.me/submissions/29c1a63e-2db7-42f6-953a-f2b60fd9fb92

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_dd.Thm_OAI_UniversalTensorSquare_sg602
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [6,6,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg602 _root_.OAI.UniversalTensorSquare.sg1330

end UniversalTensorSquare
end
end OAI
