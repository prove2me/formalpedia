-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21383
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:08.205513+00:00
-- url     : https://prove2.me/submissions/3b40ca2d-8f76-4cbb-ad6e-26f71e726f9e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_29.hex_e6.Thm_OAI_UniversalTensorSquare_sg2585
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,8,4,3,2,2,2,2,1,1] [9,8,7,3,2,2,1,1,1,1] := by
  have h12 : RowSquare [6,4,2,1,1,1,1,1] [7,3,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg2585
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5236

end UniversalTensorSquare
end
end OAI
