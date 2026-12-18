-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33848
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:26.712946+00:00
-- url     : https://prove2.me/submissions/eee2b46d-d0b6-4515-b8b4-d1d837d657a6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_31.Thm_OAI_UniversalTensorSquare_sg19624
import Theorems.hex_b5.hex_75.Thm_OAI_UniversalTensorSquare_sg18924

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,5,4,4,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19624 _root_.OAI.UniversalTensorSquare.sg18924

end UniversalTensorSquare
end
end OAI
