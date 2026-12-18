-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30145
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:05.054624+00:00
-- url     : https://prove2.me/submissions/d1c0258d-2740-4d63-b973-4eaa0c2ff24c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_ad.hex_a0.Thm_OAI_UniversalTensorSquare_sg8221
import Theorems.hex_bd.hex_a9.Thm_OAI_UniversalTensorSquare_sg5630

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,3,2,2,2,2,2,2,1,1,1,1,1] := by
  have h12 : RowSquare [6,6,3,2,1,1,1,1,1,1,1,1] [8,3,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg8221
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5630

end UniversalTensorSquare
end
end OAI
