-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36905
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:59.158961+00:00
-- url     : https://prove2.me/submissions/f8f3bb0a-6f1b-420c-9246-aef3ddcfce69

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_97.Thm_OAI_UniversalTensorSquare_sg18917
import Theorems.hex_c4.hex_e8.Thm_OAI_UniversalTensorSquare_sg19817

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,6,5,4,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18917 _root_.OAI.UniversalTensorSquare.sg19817

end UniversalTensorSquare
end
end OAI
