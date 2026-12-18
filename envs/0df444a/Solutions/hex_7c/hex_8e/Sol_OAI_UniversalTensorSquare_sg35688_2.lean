-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35688
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:46.052572+00:00
-- url     : https://prove2.me/submissions/e8334cff-6334-47d9-aaf4-4387d69dfe19

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_18.Thm_OAI_UniversalTensorSquare_sg20525
import Theorems.hex_92.hex_19.Thm_OAI_UniversalTensorSquare_sg17524

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,6,6,6,6,5,4,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20525 _root_.OAI.UniversalTensorSquare.sg17524

end UniversalTensorSquare
end
end OAI
