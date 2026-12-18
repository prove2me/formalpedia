-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30044
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:12.781634+00:00
-- url     : https://prove2.me/submissions/9a66c019-b2ce-40e7-874a-4dd8b0c293bd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_42.Thm_OAI_UniversalTensorSquare_sg6119
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_f9.hex_6d.Thm_OAI_UniversalTensorSquare_sg6994

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,4,3,3,3,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [8,4,4,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6119 _root_.OAI.UniversalTensorSquare.sg12
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6994

end UniversalTensorSquare
end
end OAI
