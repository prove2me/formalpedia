-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41195
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:07.433633+00:00
-- url     : https://prove2.me/submissions/4f906d2a-66f6-438e-a06a-2152079c405b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_af.hex_ef.Thm_OAI_UniversalTensorSquare_sg18762

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,9,5,5,5,5,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20316 _root_.OAI.UniversalTensorSquare.sg18762

end UniversalTensorSquare
end
end OAI
