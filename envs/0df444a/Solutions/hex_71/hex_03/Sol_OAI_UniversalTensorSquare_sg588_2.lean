-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg588
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:17.027299+00:00
-- url     : https://prove2.me/submissions/d638db9b-ad20-4c2c-baf2-6da40397f200

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_df.hex_f5.Thm_OAI_UniversalTensorSquare_sg52

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,1,1,1,1] [2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg52

end UniversalTensorSquare
end
end OAI
