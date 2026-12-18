-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29871
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:39.824085+00:00
-- url     : https://prove2.me/submissions/5ef7f81e-82de-4c3e-af79-c767d29d9e62

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_5c.hex_98.Thm_OAI_UniversalTensorSquare_sg10279

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,5,4,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10279

end UniversalTensorSquare
end
end OAI
