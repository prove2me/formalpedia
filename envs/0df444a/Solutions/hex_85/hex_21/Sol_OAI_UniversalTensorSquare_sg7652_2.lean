-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7652
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:23.511542+00:00
-- url     : https://prove2.me/submissions/0dd51ce5-d8c7-49fb-b841-7a51a8ab4d2b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1e.hex_3d.Thm_OAI_UniversalTensorSquare_sg891
import Theorems.hex_b1.hex_63.Thm_OAI_UniversalTensorSquare_sg1015

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [6,6,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg891 _root_.OAI.UniversalTensorSquare.sg1015

end UniversalTensorSquare
end
end OAI
