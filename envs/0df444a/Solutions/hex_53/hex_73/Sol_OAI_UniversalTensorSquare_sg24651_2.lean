-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24651
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:37.795824+00:00
-- url     : https://prove2.me/submissions/114aaf6f-2739-4825-b1bd-e751d4cd01e5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_08.hex_a1.Thm_OAI_UniversalTensorSquare_sg19
import Theorems.hex_2d.hex_dc.Thm_OAI_UniversalTensorSquare_sg7250
import Theorems.hex_6b.hex_37.Thm_OAI_UniversalTensorSquare_sg5854

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,2,2,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [9,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19 _root_.OAI.UniversalTensorSquare.sg7250
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5854

end UniversalTensorSquare
end
end OAI
