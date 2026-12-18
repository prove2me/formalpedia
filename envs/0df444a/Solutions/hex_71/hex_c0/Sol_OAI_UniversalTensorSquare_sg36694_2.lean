-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36694
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:23.587847+00:00
-- url     : https://prove2.me/submissions/9e633262-21fc-4d48-a8fb-df135af9b2ef

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_ca.hex_95.Thm_OAI_UniversalTensorSquare_sg17230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,6,6,6,6,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17230

end UniversalTensorSquare
end
end OAI
