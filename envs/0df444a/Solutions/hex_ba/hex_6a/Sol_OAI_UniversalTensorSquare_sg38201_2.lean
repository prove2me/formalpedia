-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38201
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:19.161582+00:00
-- url     : https://prove2.me/submissions/057bd9b6-7bcc-48db-ad63-e5ae61fc6adf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_86.hex_77.Thm_OAI_UniversalTensorSquare_sg12925
import Theorems.hex_72.hex_c2.Thm_OAI_UniversalTensorSquare_sg358
import Theorems.hex_1d.hex_67.Thm_OAI_UniversalTensorSquare_sg14607

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,4,4,4,2,2,2,2,2,2] := by
  have h12 : RowSquare [11,9,3,2,1,1,1,1,1,1,1,1,1] [5,5,5,5,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12925 _root_.OAI.UniversalTensorSquare.sg358
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14607

end UniversalTensorSquare
end
end OAI
