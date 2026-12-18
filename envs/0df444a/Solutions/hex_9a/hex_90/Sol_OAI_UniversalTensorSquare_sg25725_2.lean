-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25725
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:37.922133+00:00
-- url     : https://prove2.me/submissions/b7048a01-6fa2-4220-96a4-1aaa5d6c262b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_c9.Thm_OAI_UniversalTensorSquare_sg8884
import Theorems.hex_c2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8995

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,5,5,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8884 _root_.OAI.UniversalTensorSquare.sg8995

end UniversalTensorSquare
end
end OAI
