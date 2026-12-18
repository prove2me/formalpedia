-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:53.275369+00:00
-- url     : https://prove2.me/submissions/d9a4ec41-94a6-4545-b537-5dec72b65cb2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_cb.Thm_OAI_UniversalTensorSquare_sg31942
import Theorems.hex_f4.hex_16.Thm_OAI_UniversalTensorSquare_sg459
import Theorems.hex_cc.hex_53.Thm_OAI_UniversalTensorSquare_sg490

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,8,6,5,2,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,5,4,3,3,2,2,2,2,2,2,2,1,1] [9,9,9,6,5,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg31942 _root_.OAI.UniversalTensorSquare.sg459
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg490

end UniversalTensorSquare
end
end OAI
