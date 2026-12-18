-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24231
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:35:22.146928+00:00
-- url     : https://prove2.me/submissions/f9c36db6-dca0-445c-818a-031be457b9bf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_9c.hex_4e.Thm_OAI_UniversalTensorSquare_sg5420
import Theorems.hex_54.hex_4e.Thm_OAI_UniversalTensorSquare_sg9287

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,4,4,3,3,3,2,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [5,4,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5420
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9287

end UniversalTensorSquare
end
end OAI
