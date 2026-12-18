-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25198
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:37.832296+00:00
-- url     : https://prove2.me/submissions/5d35bb4d-1b25-4e4d-a3a2-c4140291d8a7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275
import Theorems.hex_d0.hex_d9.Thm_OAI_UniversalTensorSquare_sg10601

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,5,4,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,5,3,2,1,1,1,1,1,1] [9,4,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg5275
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10601

end UniversalTensorSquare
end
end OAI
