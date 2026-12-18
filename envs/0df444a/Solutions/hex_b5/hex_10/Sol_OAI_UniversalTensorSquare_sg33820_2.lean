-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33820
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:26.040562+00:00
-- url     : https://prove2.me/submissions/ebff27f4-a84c-459b-8e91-6368f9a8d67c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_8f.Thm_OAI_UniversalTensorSquare_sg15677
import Theorems.hex_84.hex_cd.Thm_OAI_UniversalTensorSquare_sg20906

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,4,4,4,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15677 _root_.OAI.UniversalTensorSquare.sg20906

end UniversalTensorSquare
end
end OAI
