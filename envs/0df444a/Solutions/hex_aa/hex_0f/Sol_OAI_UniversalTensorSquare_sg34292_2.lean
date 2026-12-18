-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34292
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:40.860585+00:00
-- url     : https://prove2.me/submissions/f14e270a-9393-4aab-bc66-5db46b20bfc5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_13.hex_57.Thm_OAI_UniversalTensorSquare_sg20509
import Theorems.hex_fa.hex_f4.Thm_OAI_UniversalTensorSquare_sg13735

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,9,4,4,3,2,2,2,2,2] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [5,5,5,4,2,2,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20509
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13735

end UniversalTensorSquare
end
end OAI
