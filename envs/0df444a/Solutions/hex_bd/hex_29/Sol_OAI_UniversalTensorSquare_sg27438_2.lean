-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27438
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:37.127976+00:00
-- url     : https://prove2.me/submissions/bd1de49c-4e17-4df8-92cd-7ada657862d6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_50.hex_d5.Thm_OAI_UniversalTensorSquare_sg9732

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,6,5,4,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9732

end UniversalTensorSquare
end
end OAI
