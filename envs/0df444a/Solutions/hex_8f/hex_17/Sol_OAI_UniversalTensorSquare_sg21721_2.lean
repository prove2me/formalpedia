-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21721
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:44.084668+00:00
-- url     : https://prove2.me/submissions/cb791e1e-338e-4484-8e98-170572707700

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_cd.hex_76.Thm_OAI_UniversalTensorSquare_sg3912
import Theorems.hex_d1.hex_7c.Thm_OAI_UniversalTensorSquare_sg6822

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,4,4,3,3,3,2] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [4,4,3,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg3912
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6822

end UniversalTensorSquare
end
end OAI
