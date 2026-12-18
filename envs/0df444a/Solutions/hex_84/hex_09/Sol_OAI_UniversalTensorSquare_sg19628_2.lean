-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19628
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:46.702033+00:00
-- url     : https://prove2.me/submissions/041ddd3e-2e86-4ef8-8606-900f69d21383

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d7.hex_9e.Thm_OAI_UniversalTensorSquare_sg4158
import Theorems.hex_34.hex_5e.Thm_OAI_UniversalTensorSquare_sg3533

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [7,5,5,5,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4158 _root_.OAI.UniversalTensorSquare.sg3533

end UniversalTensorSquare
end
end OAI
