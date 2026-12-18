-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23872
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:59.017158+00:00
-- url     : https://prove2.me/submissions/2cff1695-28c6-4f62-94a7-9b35f1aa3daa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_a4.Thm_OAI_UniversalTensorSquare_sg8798
import Theorems.hex_2c.hex_d1.Thm_OAI_UniversalTensorSquare_sg9169

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,5,4,4,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8798 _root_.OAI.UniversalTensorSquare.sg9169

end UniversalTensorSquare
end
end OAI
