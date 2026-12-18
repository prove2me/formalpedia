-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34435
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:15.302147+00:00
-- url     : https://prove2.me/submissions/75662e9a-b5c6-4319-b70e-6cef8b0ccdc1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_e9.Thm_OAI_UniversalTensorSquare_sg20739
import Theorems.hex_13.hex_1f.Thm_OAI_UniversalTensorSquare_sg16253

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,8,4,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20739 _root_.OAI.UniversalTensorSquare.sg16253

end UniversalTensorSquare
end
end OAI
