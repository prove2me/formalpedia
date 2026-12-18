-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11863
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:45.840483+00:00
-- url     : https://prove2.me/submissions/7fb2a9e5-82fd-482c-9e53-bece668ac4bf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808
import Theorems.hex_34.hex_e6.Thm_OAI_UniversalTensorSquare_sg2549

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [5,5,5,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg808 _root_.OAI.UniversalTensorSquare.sg2549

end UniversalTensorSquare
end
end OAI
