-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9463
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:20.847589+00:00
-- url     : https://prove2.me/submissions/67464adc-46bb-4d31-a35a-566258ff4774

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_46.hex_4d.Thm_OAI_UniversalTensorSquare_sg3576
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [4,4,4,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3576 _root_.OAI.UniversalTensorSquare.sg178

end UniversalTensorSquare
end
end OAI
