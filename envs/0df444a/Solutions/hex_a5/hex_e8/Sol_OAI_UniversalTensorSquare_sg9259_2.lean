-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9259
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:22.252226+00:00
-- url     : https://prove2.me/submissions/55d039ef-2837-4ab5-b672-2f12b3729118

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a4.hex_ae.Thm_OAI_UniversalTensorSquare_sg1947
import Theorems.hex_0d.hex_58.Thm_OAI_UniversalTensorSquare_sg841

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,4,4,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1947 _root_.OAI.UniversalTensorSquare.sg841

end UniversalTensorSquare
end
end OAI
