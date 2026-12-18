-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8638
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:38.5345+00:00
-- url     : https://prove2.me/submissions/ce50acf6-469f-4b87-9f1d-1a673eced288

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a0.hex_d7.Thm_OAI_UniversalTensorSquare_sg939
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1] [6,6,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg939 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
