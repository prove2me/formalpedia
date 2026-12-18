-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35681
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:46.038515+00:00
-- url     : https://prove2.me/submissions/1353427e-e87c-44d3-a496-44e2bf560286

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_88.hex_e9.Thm_OAI_UniversalTensorSquare_sg20739
import Theorems.hex_0d.hex_22.Thm_OAI_UniversalTensorSquare_sg16399

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,6,6,6,5,5,5,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20739 _root_.OAI.UniversalTensorSquare.sg16399

end UniversalTensorSquare
end
end OAI
