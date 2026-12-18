-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11894
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:02.903868+00:00
-- url     : https://prove2.me/submissions/d7c0ff2a-495c-4dc9-94cf-e46b9cd05848

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2e.hex_c7.Thm_OAI_UniversalTensorSquare_sg241
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_4a.hex_22.Thm_OAI_UniversalTensorSquare_sg2050

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,3,3,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [6,5] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg241 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2050

end UniversalTensorSquare
end
end OAI
