-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11972
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:16.427672+00:00
-- url     : https://prove2.me/submissions/baeca0ad-e4f0-45e7-8b8f-93476a31445c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_f4.hex_16.Thm_OAI_UniversalTensorSquare_sg459
import Theorems.hex_f7.hex_cd.Thm_OAI_UniversalTensorSquare_sg2046

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,3,3,3,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [5,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg459
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2046

end UniversalTensorSquare
end
end OAI
