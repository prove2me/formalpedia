-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26782
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:31.70516+00:00
-- url     : https://prove2.me/submissions/bd9e5e01-d0b0-4f97-8a82-f8d342959644

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_df.hex_53.Thm_OAI_UniversalTensorSquare_sg5500
import Theorems.hex_65.hex_e0.Thm_OAI_UniversalTensorSquare_sg6906

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,2,2,2,2,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [12,5,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg5500
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6906

end UniversalTensorSquare
end
end OAI
