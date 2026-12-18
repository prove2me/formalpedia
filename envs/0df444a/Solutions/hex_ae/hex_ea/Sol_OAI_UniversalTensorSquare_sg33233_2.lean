-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33233
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:32.777499+00:00
-- url     : https://prove2.me/submissions/02c6ef13-52db-40f5-aed2-43ea385fb0fe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_38.hex_ea.Thm_OAI_UniversalTensorSquare_sg19725

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,9,5,4,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18910 _root_.OAI.UniversalTensorSquare.sg19725

end UniversalTensorSquare
end
end OAI
