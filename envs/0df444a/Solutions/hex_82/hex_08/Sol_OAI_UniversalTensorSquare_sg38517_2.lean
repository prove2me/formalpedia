-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38517
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:50.311993+00:00
-- url     : https://prove2.me/submissions/db1555be-b71f-41c9-9b53-181baa78b667

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_f2.Thm_OAI_UniversalTensorSquare_sg18914
import Theorems.hex_dc.hex_dc.Thm_OAI_UniversalTensorSquare_sg20310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,6,4,4,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18914 _root_.OAI.UniversalTensorSquare.sg20310

end UniversalTensorSquare
end
end OAI
