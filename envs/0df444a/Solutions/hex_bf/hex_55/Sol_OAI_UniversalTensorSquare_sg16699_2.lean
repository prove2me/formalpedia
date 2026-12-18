-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16699
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:12.307597+00:00
-- url     : https://prove2.me/submissions/25e63198-e524-4e1b-a657-6391bc85bb04

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_7d.Thm_OAI_UniversalTensorSquare_sg4968
import Theorems.hex_82.hex_20.Thm_OAI_UniversalTensorSquare_sg2636

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [7,5,5,5,5,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4968 _root_.OAI.UniversalTensorSquare.sg2636

end UniversalTensorSquare
end
end OAI
