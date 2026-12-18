-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35527
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:05.973924+00:00
-- url     : https://prove2.me/submissions/6ba9c33f-ca36-490b-950f-ed0fb8e69499

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e3.hex_c2.Thm_OAI_UniversalTensorSquare_sg1682
import Theorems.hex_3b.hex_fe.Thm_OAI_UniversalTensorSquare_sg14312
import Theorems.hex_f5.hex_20.Thm_OAI_UniversalTensorSquare_sg11213

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,7,6,6,6,5,5,3,2,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [6,6,5,5,5,5,2,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1682 _root_.OAI.UniversalTensorSquare.sg14312
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11213

end UniversalTensorSquare
end
end OAI
