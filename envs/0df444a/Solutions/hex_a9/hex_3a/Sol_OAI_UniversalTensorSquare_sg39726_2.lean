-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39726
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:46.431511+00:00
-- url     : https://prove2.me/submissions/7eb09ac9-e39e-4e0c-93d8-a1b6ec5dc75a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_0d.hex_db.Thm_OAI_UniversalTensorSquare_sg17543

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,7,7,4,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17543

end UniversalTensorSquare
end
end OAI
