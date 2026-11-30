-- Prove2me | solution 1 for QEC.Distillation.Ngu24Binary.binaryFamily_tensor_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T12:52:00.670809+00:00
-- url     : https://prove2.me/submissions/9b08461a-8051-4db7-a955-f4f346b13e1a

import Definitions.hex_8a.hex_f3.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryParameters
import Definitions.hex_61.hex_dc.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinarySelfDual
import Definitions.hex_20.hex_31.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryCubicBridge
import Definitions.hex_f6.hex_eb.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryTensorEncoding
import Definitions.hex_fc.hex_54.Def_QEC_Distillation_MultiplicativeQuditProtocol_BinaryFamily
import Theorems.hex_dc.hex_66.Thm_QEC_Distillation_Ngu24Binary_binaryFamily_tagged_intertwining
import Theorems.hex_cf.hex_23.Thm_QEC_Distillation_Ngu24Binary_binaryTaggedEncodingIsometry_eq_tensorCube


set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Ngu24Binary
open Coding Semantics Ngu24MultiplicativeCSS
open Coding.AlgebraicGeometry.F256GarciaStichtenoth
open Filter
namespace QEC.Distillation.Ngu24Binary
theorem _root_.solution (i : Nat)
    (psi : TaggedThreeCopyRegister (ZMod 2) (Fin (f256MultiplicationLogicalCount i))) :
    binaryPhysicalCCZ
        (taggedTensorCube (ZMod 2) (Fin (f256MultiplicationLogicalCount i))
          ((f256SourceInput i).PivotComplement × Fin 512) (binaryEncodingIsometry i).toLinearMap psi) =
      taggedTensorCube (ZMod 2) (Fin (f256MultiplicationLogicalCount i))
        ((f256SourceInput i).PivotComplement × Fin 512) (binaryEncodingIsometry i).toLinearMap
          (binaryLogicalCCZ psi) := by
  rw [← binaryTaggedEncodingIsometry_eq_tensorCube,
    ← binaryTaggedEncodingIsometry_eq_tensorCube]
  exact binaryFamily_tagged_intertwining i psi
end QEC.Distillation.Ngu24Binary
