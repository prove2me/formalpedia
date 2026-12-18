-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7307
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:49.252789+00:00
-- url     : https://prove2.me/submissions/4e716a8a-8b4f-453d-9ae2-92a0f76de623

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [4,4,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg889 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI
