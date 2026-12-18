-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32727
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:52.941619+00:00
-- url     : https://prove2.me/submissions/4a2a1ada-de89-4541-88c4-c79a457c1c51

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_ca.hex_95.Thm_OAI_UniversalTensorSquare_sg17230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,9,9,8,8,7,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17230

end UniversalTensorSquare
end
end OAI
