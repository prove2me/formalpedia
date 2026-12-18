-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25536
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:05.534267+00:00
-- url     : https://prove2.me/submissions/fe00746d-9945-4f4f-b829-75a3887843cd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_46.hex_17.Thm_OAI_UniversalTensorSquare_sg6735
import Theorems.hex_7b.hex_42.Thm_OAI_UniversalTensorSquare_sg55
import Theorems.hex_2f.hex_3d.Thm_OAI_UniversalTensorSquare_sg4748

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,4,4,4,3,3,3,1] := by
  have h12 : RowSquare [7,6,3,2,1,1,1,1,1,1,1,1] [6,6,6,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6735 _root_.OAI.UniversalTensorSquare.sg55
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg4748

end UniversalTensorSquare
end
end OAI
