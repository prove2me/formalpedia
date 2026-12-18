-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40434
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:51.373485+00:00
-- url     : https://prove2.me/submissions/d5298e9e-f67a-48c8-96fa-b418377d0944

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640
import Theorems.hex_13.hex_c9.Thm_OAI_UniversalTensorSquare_sg16804

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,7,6,6,6,6,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20640 _root_.OAI.UniversalTensorSquare.sg16804

end UniversalTensorSquare
end
end OAI
