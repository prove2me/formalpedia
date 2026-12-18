-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25760
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:13.32388+00:00
-- url     : https://prove2.me/submissions/792c4192-43f3-4a3d-9662-c87b98c066dc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_da.hex_2e.Thm_OAI_UniversalTensorSquare_sg7453
import Theorems.hex_12.hex_e7.Thm_OAI_UniversalTensorSquare_sg6915

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,4,4,3,3,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [7,4,4,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg7453
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6915

end UniversalTensorSquare
end
end OAI
