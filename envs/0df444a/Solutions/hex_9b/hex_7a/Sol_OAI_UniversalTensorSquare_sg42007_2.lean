-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:28.043363+00:00
-- url     : https://prove2.me/submissions/c011b7dc-a3b5-4b30-b410-6de4d6c5b21e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_7a.Thm_OAI_UniversalTensorSquare_sg20887
import Theorems.hex_fb.hex_c2.Thm_OAI_UniversalTensorSquare_sg15805

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,8,6,5,4,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20887 _root_.OAI.UniversalTensorSquare.sg15805

end UniversalTensorSquare
end
end OAI
