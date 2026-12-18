-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29496
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:34.773694+00:00
-- url     : https://prove2.me/submissions/88edfa22-5602-4139-afcf-e112d239081f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_4e.hex_67.Thm_OAI_UniversalTensorSquare_sg10217

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,4,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10217

end UniversalTensorSquare
end
end OAI
