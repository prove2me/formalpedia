-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7378
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:37.47871+00:00
-- url     : https://prove2.me/submissions/a8d03451-84e2-4720-a3d8-1be1a7be4dd8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_12.Thm_OAI_UniversalTensorSquare_sg890
import Theorems.hex_fb.hex_7f.Thm_OAI_UniversalTensorSquare_sg1043

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [6,4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg890 _root_.OAI.UniversalTensorSquare.sg1043

end UniversalTensorSquare
end
end OAI
