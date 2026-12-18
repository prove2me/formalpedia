-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27373
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:36.861828+00:00
-- url     : https://prove2.me/submissions/7429e635-8e78-4386-8f6d-352115397b0e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_03.Thm_OAI_UniversalTensorSquare_sg8660
import Theorems.hex_1d.hex_73.Thm_OAI_UniversalTensorSquare_sg9734

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,4,3,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8660 _root_.OAI.UniversalTensorSquare.sg9734

end UniversalTensorSquare
end
end OAI
