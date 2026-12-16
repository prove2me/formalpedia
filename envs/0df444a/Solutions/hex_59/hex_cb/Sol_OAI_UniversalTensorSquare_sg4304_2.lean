-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4304
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:19.501251+00:00
-- url     : https://prove2.me/submissions/b803261b-49fd-4fd6-8c00-b1b9caa5e621

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_95.hex_56.Thm_OAI_UniversalTensorSquare_sg809

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,2,1,1,1] [3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg809

end UniversalTensorSquare
end
end OAI
