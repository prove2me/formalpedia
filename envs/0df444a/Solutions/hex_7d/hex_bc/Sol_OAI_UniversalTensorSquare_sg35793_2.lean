-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35793
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:26.528559+00:00
-- url     : https://prove2.me/submissions/c8240020-d3e0-40fd-b3de-ac8372e0e7cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_18.Thm_OAI_UniversalTensorSquare_sg20525
import Theorems.hex_12.hex_5f.Thm_OAI_UniversalTensorSquare_sg17737

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,7,6,6,5,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20525 _root_.OAI.UniversalTensorSquare.sg17737

end UniversalTensorSquare
end
end OAI
