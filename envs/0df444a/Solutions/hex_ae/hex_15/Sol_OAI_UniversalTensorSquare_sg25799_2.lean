-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25799
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:56.298458+00:00
-- url     : https://prove2.me/submissions/34d5c39e-0673-4fc2-8062-d95ab9898fc6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_26.Thm_OAI_UniversalTensorSquare_sg8730
import Theorems.hex_5a.hex_68.Thm_OAI_UniversalTensorSquare_sg9479

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,5,5,4,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8730 _root_.OAI.UniversalTensorSquare.sg9479

end UniversalTensorSquare
end
end OAI
