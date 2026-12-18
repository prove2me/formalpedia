-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42863
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:57.597791+00:00
-- url     : https://prove2.me/submissions/071659eb-12b0-4931-824a-fb0851267ac8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_1f.hex_bb.Thm_OAI_UniversalTensorSquare_sg15644
import Theorems.hex_19.hex_dd.Thm_OAI_UniversalTensorSquare_sg13776

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,8,6,6,6,6,6,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [7,6,3,3,3,3,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg42 _root_.OAI.UniversalTensorSquare.sg15644
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13776

end UniversalTensorSquare
end
end OAI
