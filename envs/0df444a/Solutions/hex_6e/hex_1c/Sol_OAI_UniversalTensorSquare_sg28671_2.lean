-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28671
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:33.476058+00:00
-- url     : https://prove2.me/submissions/75083437-9a78-4f6a-8245-3ec870a7fc3a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_90.hex_42.Thm_OAI_UniversalTensorSquare_sg6119
import Theorems.hex_60.hex_c3.Thm_OAI_UniversalTensorSquare_sg9867

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,3,3,3,3,3,3,2,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,4,4,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6119
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9867

end UniversalTensorSquare
end
end OAI
