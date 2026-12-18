-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25878
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:11.742922+00:00
-- url     : https://prove2.me/submissions/54f8564a-2916-4d65-bbb0-49cd93ff359e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_f3.Thm_OAI_UniversalTensorSquare_sg8726
import Theorems.hex_2b.hex_2b.Thm_OAI_UniversalTensorSquare_sg9492

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,6,5,4,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8726 _root_.OAI.UniversalTensorSquare.sg9492

end UniversalTensorSquare
end
end OAI
