-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34895
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:46.125023+00:00
-- url     : https://prove2.me/submissions/5b10560a-3993-47de-bd04-ffad4046ac7e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_77.hex_3b.Thm_OAI_UniversalTensorSquare_sg17327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,7,6,6,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17327

end UniversalTensorSquare
end
end OAI
