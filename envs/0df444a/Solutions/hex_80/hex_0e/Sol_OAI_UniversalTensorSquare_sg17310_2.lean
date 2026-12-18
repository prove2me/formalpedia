-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17310
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:34.736746+00:00
-- url     : https://prove2.me/submissions/f0f5703f-a811-4f41-8b8f-c1f03a464b89

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_b0.Thm_OAI_UniversalTensorSquare_sg3556
import Theorems.hex_4d.hex_7c.Thm_OAI_UniversalTensorSquare_sg4309

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [7,7,6,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3556 _root_.OAI.UniversalTensorSquare.sg4309

end UniversalTensorSquare
end
end OAI
