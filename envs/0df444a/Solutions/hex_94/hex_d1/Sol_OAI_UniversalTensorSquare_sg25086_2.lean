-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25086
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:06.865541+00:00
-- url     : https://prove2.me/submissions/04b35900-c4c5-4419-aff3-b978cd7be7f9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_df.hex_53.Thm_OAI_UniversalTensorSquare_sg5500
import Theorems.hex_ec.hex_77.Thm_OAI_UniversalTensorSquare_sg6910

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,2,2,2,2,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [10,7,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg23 _root_.OAI.UniversalTensorSquare.sg5500
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6910

end UniversalTensorSquare
end
end OAI
