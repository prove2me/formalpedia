-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36266
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:47.829949+00:00
-- url     : https://prove2.me/submissions/5eba30e8-1249-4f21-af09-a8baef478c5a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_5f.hex_cd.Thm_OAI_UniversalTensorSquare_sg17413

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,7,7,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17413

end UniversalTensorSquare
end
end OAI
