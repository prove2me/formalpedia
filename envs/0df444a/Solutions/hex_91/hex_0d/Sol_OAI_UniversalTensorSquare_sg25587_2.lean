-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25587
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:45.185128+00:00
-- url     : https://prove2.me/submissions/aaed844e-ee05-42bd-a8d5-52c0984d2ef9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_39.hex_40.Thm_OAI_UniversalTensorSquare_sg8535
import Theorems.hex_0a.hex_f3.Thm_OAI_UniversalTensorSquare_sg10100

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,5,5,4,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8535 _root_.OAI.UniversalTensorSquare.sg10100

end UniversalTensorSquare
end
end OAI
