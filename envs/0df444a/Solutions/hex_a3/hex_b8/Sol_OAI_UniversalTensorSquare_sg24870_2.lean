-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24870
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:47.353637+00:00
-- url     : https://prove2.me/submissions/cf674ea7-7888-457f-bbcb-8c872dce7b7a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_42.Thm_OAI_UniversalTensorSquare_sg5129
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_cb.hex_79.Thm_OAI_UniversalTensorSquare_sg10388

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,5,3,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [6,3,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5129 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10388

end UniversalTensorSquare
end
end OAI
