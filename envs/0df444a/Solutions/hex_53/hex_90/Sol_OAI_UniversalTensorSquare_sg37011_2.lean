-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37011
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:00.694498+00:00
-- url     : https://prove2.me/submissions/4f5b4460-c9bd-4d26-a7cc-6dd91c3db39c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_31.Thm_OAI_UniversalTensorSquare_sg19624
import Theorems.hex_f6.hex_d2.Thm_OAI_UniversalTensorSquare_sg19161

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,8,3,2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19624 _root_.OAI.UniversalTensorSquare.sg19161

end UniversalTensorSquare
end
end OAI
