-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36621
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:20.920853+00:00
-- url     : https://prove2.me/submissions/539804e2-93ec-4dd3-9ed6-4ef6767b7ac0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_31.Thm_OAI_UniversalTensorSquare_sg19624
import Theorems.hex_99.hex_57.Thm_OAI_UniversalTensorSquare_sg19152

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,5,5,5,4,4,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19624 _root_.OAI.UniversalTensorSquare.sg19152

end UniversalTensorSquare
end
end OAI
