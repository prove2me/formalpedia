-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24376
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:36.461696+00:00
-- url     : https://prove2.me/submissions/6aee8013-b63a-4964-92d8-89af5e37b7c0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_08.hex_a1.Thm_OAI_UniversalTensorSquare_sg19
import Theorems.hex_1a.hex_5c.Thm_OAI_UniversalTensorSquare_sg5579
import Theorems.hex_30.hex_d9.Thm_OAI_UniversalTensorSquare_sg8117

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,6,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,1,1,1,1,1,1,1,1] [10,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19 _root_.OAI.UniversalTensorSquare.sg5579
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8117

end UniversalTensorSquare
end
end OAI
