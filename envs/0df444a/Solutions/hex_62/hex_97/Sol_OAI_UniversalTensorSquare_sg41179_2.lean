-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41179
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:07.250458+00:00
-- url     : https://prove2.me/submissions/fe5f6cb3-25c3-49cd-8f65-9e2a74dd73ca

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_7a.Thm_OAI_UniversalTensorSquare_sg20887
import Theorems.hex_af.hex_80.Thm_OAI_UniversalTensorSquare_sg15735

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,8,8,8,5,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20887 _root_.OAI.UniversalTensorSquare.sg15735

end UniversalTensorSquare
end
end OAI
