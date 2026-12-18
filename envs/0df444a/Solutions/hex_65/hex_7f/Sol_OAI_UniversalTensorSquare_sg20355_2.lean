-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20355
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:30.010569+00:00
-- url     : https://prove2.me/submissions/75b6cfb6-d5cc-4f22-a4aa-2a2922214a20

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_b7.hex_be.Thm_OAI_UniversalTensorSquare_sg14433

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,3,2,1,1,1,1,1,1,1,1,1,1,1] [7,7,6,6,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg14433

end UniversalTensorSquare
end
end OAI
