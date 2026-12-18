-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11956
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:16.83215+00:00
-- url     : https://prove2.me/submissions/1b6cde85-faca-4bb7-a27e-7d0cc83f10c2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_4d.hex_29.Thm_OAI_UniversalTensorSquare_sg2551

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [4,2,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg2551

end UniversalTensorSquare
end
end OAI
