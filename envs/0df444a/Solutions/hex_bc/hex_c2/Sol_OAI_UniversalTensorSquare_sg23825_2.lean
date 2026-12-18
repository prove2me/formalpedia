-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23825
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:34.483511+00:00
-- url     : https://prove2.me/submissions/f44e0f5c-0507-4e7d-8b88-6e39aa5bb5be

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_74.hex_c2.Thm_OAI_UniversalTensorSquare_sg8861
import Theorems.hex_66.hex_52.Thm_OAI_UniversalTensorSquare_sg8985

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,5,4,4,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8861 _root_.OAI.UniversalTensorSquare.sg8985

end UniversalTensorSquare
end
end OAI
