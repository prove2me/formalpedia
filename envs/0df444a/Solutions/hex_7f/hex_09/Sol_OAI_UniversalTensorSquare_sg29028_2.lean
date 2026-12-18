-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29028
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:20.570507+00:00
-- url     : https://prove2.me/submissions/d5e1b8cd-ffe3-49e7-a772-e3ed29f4f90a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7b.hex_07.Thm_OAI_UniversalTensorSquare_sg6049
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_82.hex_c6.Thm_OAI_UniversalTensorSquare_sg8345

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,5,4,4,2,2,2,1,1] := by
  have h12 : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1] [7,4,4,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6049 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8345

end UniversalTensorSquare
end
end OAI
