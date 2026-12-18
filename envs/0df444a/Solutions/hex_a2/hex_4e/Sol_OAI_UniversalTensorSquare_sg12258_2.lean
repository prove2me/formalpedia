-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12258
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:00.031076+00:00
-- url     : https://prove2.me/submissions/58efa999-8862-4de3-84a0-b90a0e3fd58a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_29.hex_e6.Thm_OAI_UniversalTensorSquare_sg2585
import Theorems.hex_37.hex_51.Thm_OAI_UniversalTensorSquare_sg771

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [8,6,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2585 _root_.OAI.UniversalTensorSquare.sg771

end UniversalTensorSquare
end
end OAI
