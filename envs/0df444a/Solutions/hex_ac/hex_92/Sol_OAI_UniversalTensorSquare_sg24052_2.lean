-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24052
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:20.644908+00:00
-- url     : https://prove2.me/submissions/3e6d6852-a28b-4ff7-aab4-e00a7f611580

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_ec.Thm_OAI_UniversalTensorSquare_sg143
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747
import Theorems.hex_38.hex_aa.Thm_OAI_UniversalTensorSquare_sg5858

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,5,5,5,4,4,2,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [5,5,4,4,4,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg143 _root_.OAI.UniversalTensorSquare.sg4747
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5858

end UniversalTensorSquare
end
end OAI
