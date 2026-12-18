-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40220
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:42.264813+00:00
-- url     : https://prove2.me/submissions/6c7611aa-11ec-4f8e-8948-45258fb48bf8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_e1.Thm_OAI_UniversalTensorSquare_sg20766
import Theorems.hex_ea.hex_a9.Thm_OAI_UniversalTensorSquare_sg16237

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,7,6,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20766 _root_.OAI.UniversalTensorSquare.sg16237

end UniversalTensorSquare
end
end OAI
