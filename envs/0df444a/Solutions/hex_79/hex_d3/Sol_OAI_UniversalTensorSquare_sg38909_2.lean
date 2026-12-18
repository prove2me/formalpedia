-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38909
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:03.38229+00:00
-- url     : https://prove2.me/submissions/b958173f-f9ea-440d-8747-42e1d15b9fab

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_cf.Thm_OAI_UniversalTensorSquare_sg20864
import Theorems.hex_98.hex_d2.Thm_OAI_UniversalTensorSquare_sg15756

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,9,9,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20864 _root_.OAI.UniversalTensorSquare.sg15756

end UniversalTensorSquare
end
end OAI
