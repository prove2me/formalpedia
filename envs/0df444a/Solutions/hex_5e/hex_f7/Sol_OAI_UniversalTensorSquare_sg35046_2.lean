-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:07.718842+00:00
-- url     : https://prove2.me/submissions/5ba3f081-b863-4c76-bfdf-abb5e91cd81c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_df.hex_e0.Thm_OAI_UniversalTensorSquare_sg13511
import Theorems.hex_4b.hex_8d.Thm_OAI_UniversalTensorSquare_sg20748

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,8,6,5,3,2,2,1,1,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,5,4,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg13511
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20748

end UniversalTensorSquare
end
end OAI
