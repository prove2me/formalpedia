-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23726
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:18.096705+00:00
-- url     : https://prove2.me/submissions/de4e6983-be90-4c62-aec2-83ec7f11d8ea

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_c9.Thm_OAI_UniversalTensorSquare_sg8884
import Theorems.hex_86.hex_d2.Thm_OAI_UniversalTensorSquare_sg9132

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,5,5,5,4,3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8884 _root_.OAI.UniversalTensorSquare.sg9132

end UniversalTensorSquare
end
end OAI
