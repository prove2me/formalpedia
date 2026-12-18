-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33100
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:11.931285+00:00
-- url     : https://prove2.me/submissions/862e2879-ac61-4b2b-adbc-83f3cff6b49c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_80.hex_1f.Thm_OAI_UniversalTensorSquare_sg18909
import Theorems.hex_dd.hex_b2.Thm_OAI_UniversalTensorSquare_sg19723

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,8,7,3,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18909 _root_.OAI.UniversalTensorSquare.sg19723

end UniversalTensorSquare
end
end OAI
