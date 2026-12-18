-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29631
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:44.099185+00:00
-- url     : https://prove2.me/submissions/00b8674c-0d08-46dd-8b18-c30f8af78321

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_f3.Thm_OAI_UniversalTensorSquare_sg8726
import Theorems.hex_7f.hex_50.Thm_OAI_UniversalTensorSquare_sg9548

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,4,4,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8726 _root_.OAI.UniversalTensorSquare.sg9548

end UniversalTensorSquare
end
end OAI
