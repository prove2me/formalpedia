-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29053
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:58.249772+00:00
-- url     : https://prove2.me/submissions/5476a5a4-8926-4589-8fd6-352fc6b330c6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_26.Thm_OAI_UniversalTensorSquare_sg8730
import Theorems.hex_91.hex_ff.Thm_OAI_UniversalTensorSquare_sg9538

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,5,5,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8730 _root_.OAI.UniversalTensorSquare.sg9538

end UniversalTensorSquare
end
end OAI
