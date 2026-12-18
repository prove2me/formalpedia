-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25017
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:26.287946+00:00
-- url     : https://prove2.me/submissions/e28c4fc4-4600-4e46-a21b-46e614195f6d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_53.Thm_OAI_UniversalTensorSquare_sg8365
import Theorems.hex_3f.hex_2b.Thm_OAI_UniversalTensorSquare_sg10617

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,6,5,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8365 _root_.OAI.UniversalTensorSquare.sg10617

end UniversalTensorSquare
end
end OAI
