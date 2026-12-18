-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25797
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:56.274643+00:00
-- url     : https://prove2.me/submissions/4c3e8392-02df-4ec4-9a21-a4df5e4e6e86

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_a0.hex_e4.Thm_OAI_UniversalTensorSquare_sg9688

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,5,5,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9688

end UniversalTensorSquare
end
end OAI
