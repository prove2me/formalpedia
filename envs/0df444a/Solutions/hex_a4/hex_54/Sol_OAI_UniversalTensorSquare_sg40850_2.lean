-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40850
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:52.571511+00:00
-- url     : https://prove2.me/submissions/86d46c5b-37b0-465a-9901-2af0a1b20df9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_af.hex_2d.Thm_OAI_UniversalTensorSquare_sg16184
import Theorems.hex_ca.hex_d5.Thm_OAI_UniversalTensorSquare_sg20792

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,7,6,6,6,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg16184 _root_.OAI.UniversalTensorSquare.sg20792

end UniversalTensorSquare
end
end OAI
