-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36690
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:23.730283+00:00
-- url     : https://prove2.me/submissions/655fd567-6618-41a0-9148-888105fa5a92

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_31.Thm_OAI_UniversalTensorSquare_sg19624
import Theorems.hex_bb.hex_e0.Thm_OAI_UniversalTensorSquare_sg18952

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,6,6,6,5,5,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19624 _root_.OAI.UniversalTensorSquare.sg18952

end UniversalTensorSquare
end
end OAI
