-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4358
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:19.506639+00:00
-- url     : https://prove2.me/submissions/29acc6ff-f0b9-4b55-b60f-e9662bd0365a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,2,2,1,1] [4,4,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg67 _root_.OAI.UniversalTensorSquare.sg889

end UniversalTensorSquare
end
end OAI
