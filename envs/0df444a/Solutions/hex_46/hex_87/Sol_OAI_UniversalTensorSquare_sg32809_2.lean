-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32809
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:54.44212+00:00
-- url     : https://prove2.me/submissions/c0b36016-1030-47d1-8d6f-08600fd32387

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f4.hex_f4.Thm_OAI_UniversalTensorSquare_sg20533
import Theorems.hex_01.hex_11.Thm_OAI_UniversalTensorSquare_sg17169

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,9,9,9,8,7,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20533 _root_.OAI.UniversalTensorSquare.sg17169

end UniversalTensorSquare
end
end OAI
