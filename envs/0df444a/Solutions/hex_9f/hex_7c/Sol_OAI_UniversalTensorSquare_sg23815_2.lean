-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23815
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:33.904992+00:00
-- url     : https://prove2.me/submissions/35b63f49-2550-4fba-b2b5-19d2a13c7cb2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_28.hex_f6.Thm_OAI_UniversalTensorSquare_sg9871

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,5,3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9871

end UniversalTensorSquare
end
end OAI
