-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29026
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:49.54382+00:00
-- url     : https://prove2.me/submissions/4aa0538f-2cf1-4468-9a00-ab79e42bdef3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_12.hex_e7.Thm_OAI_UniversalTensorSquare_sg6915
import Theorems.hex_b6.hex_54.Thm_OAI_UniversalTensorSquare_sg8434

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,5,4,4,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,4,3,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6915
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8434

end UniversalTensorSquare
end
end OAI
