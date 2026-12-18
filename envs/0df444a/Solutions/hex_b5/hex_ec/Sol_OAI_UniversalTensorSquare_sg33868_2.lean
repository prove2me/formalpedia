-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33868
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:52.837136+00:00
-- url     : https://prove2.me/submissions/6a54bb4d-076a-4b8e-8164-940216e4b5e0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_0d.Thm_OAI_UniversalTensorSquare_sg19620
import Theorems.hex_9c.hex_40.Thm_OAI_UniversalTensorSquare_sg19206

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,5,5,5,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19620 _root_.OAI.UniversalTensorSquare.sg19206

end UniversalTensorSquare
end
end OAI
