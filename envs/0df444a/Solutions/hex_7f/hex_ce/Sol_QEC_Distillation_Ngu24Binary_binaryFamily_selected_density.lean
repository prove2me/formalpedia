-- Prove2me | solution 1 for QEC.Distillation.Ngu24Binary.binaryFamily_selected_density
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T12:37:50.167211+00:00
-- url     : https://prove2.me/submissions/28769563-310f-484a-b997-1b5b027ac755

import Definitions.hex_8a.hex_f3.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryParameters
import Definitions.hex_61.hex_dc.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinarySelfDual
import Definitions.hex_20.hex_31.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryCubicBridge
import Definitions.hex_f6.hex_eb.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryTensorEncoding
import Definitions.hex_fc.hex_54.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryFamily
import Theorems.hex_24.hex_ed.Thm_QEC_Distillation_Ngu24Binary_binaryLength_eq_card
import Theorems.hex_0c.hex_54.Thm_QEC_Distillation_Ngu24Binary_binarySelectedSites_global_density


set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Ngu24Binary
open Coding Semantics Ngu24MultiplicativeCSS
open Coding.AlgebraicGeometry.F256GarciaStichtenoth
open Filter
namespace QEC.Distillation.Ngu24Binary
theorem _root_.solution (i : Nat) :
    (binaryLength i : ℚ) / 512 ≤ (binarySelectedSites (f256SourceInput i).PivotComplement).card := by
  rw [binaryLength_eq_card]
  exact binarySelectedSites_global_density _
end QEC.Distillation.Ngu24Binary
