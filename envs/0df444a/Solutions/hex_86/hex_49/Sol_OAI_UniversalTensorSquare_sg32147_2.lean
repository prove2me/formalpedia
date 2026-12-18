-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32147
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:08.945534+00:00
-- url     : https://prove2.me/submissions/c2f6aad4-6172-406d-bd7c-74640ff6270e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3b.hex_fe.Thm_OAI_UniversalTensorSquare_sg14312
import Theorems.hex_48.hex_ae.Thm_OAI_UniversalTensorSquare_sg21345

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,9,8,8,8,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14312 _root_.OAI.UniversalTensorSquare.sg21345

end UniversalTensorSquare
end
end OAI
