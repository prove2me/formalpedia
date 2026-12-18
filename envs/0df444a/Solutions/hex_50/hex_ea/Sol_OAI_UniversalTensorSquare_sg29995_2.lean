-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29995
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:09.197693+00:00
-- url     : https://prove2.me/submissions/42aaa691-55b5-495f-b638-6e0defb33c87

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_71.hex_5f.Thm_OAI_UniversalTensorSquare_sg10386

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,3,3,3,3,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [8,4,4,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg12
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10386

end UniversalTensorSquare
end
end OAI
