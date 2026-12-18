-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15790
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.960492+00:00
-- url     : https://prove2.me/submissions/9cfd8d44-392f-4604-96eb-9cceb34fc454

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_40.hex_fc.Thm_OAI_UniversalTensorSquare_sg3725
import Theorems.hex_c6.hex_c2.Thm_OAI_UniversalTensorSquare_sg4043

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,4,4,3,2,1,1,1,1,1,1,1,1,1] [7,7,7,5,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3725 _root_.OAI.UniversalTensorSquare.sg4043

end UniversalTensorSquare
end
end OAI
