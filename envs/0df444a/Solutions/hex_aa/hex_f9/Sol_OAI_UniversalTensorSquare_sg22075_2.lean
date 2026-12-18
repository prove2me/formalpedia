-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22075
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:19.421133+00:00
-- url     : https://prove2.me/submissions/71526673-55b5-4fef-95be-e3e0f1a6299d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_05.hex_e3.Thm_OAI_UniversalTensorSquare_sg6410
import Theorems.hex_bd.hex_dc.Thm_OAI_UniversalTensorSquare_sg6823

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,6,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6410 _root_.OAI.UniversalTensorSquare.sg6823

end UniversalTensorSquare
end
end OAI
