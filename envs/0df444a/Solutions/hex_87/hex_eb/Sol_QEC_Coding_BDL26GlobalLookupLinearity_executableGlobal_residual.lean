-- Prove2me | solution 1 for QEC.Coding.BDL26GlobalLookupLinearity.executableGlobal_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T00:44:21.349273+00:00
-- url     : https://prove2.me/submissions/87cb8421-8f7f-4da3-bb96-ad26ec6fb608

import Definitions.hex_6d.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoderZero
import Definitions.hex_00.hex_5a.Def_QEC_Coding_FiniteAlternatingConstruction_GlobalLookupLinearity
import Theorems.hex_4a.hex_27.Thm_QEC_Coding_BDL26GlobalLookupLinearity_residual_syndrome

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26GlobalLookupLinearity
open BDL26LevelTwoDecoder BDL26FiniteTannerSquare BDL26LevelTwoCode
open BDL26RZMap1CoordinateBridge
open scoped BigOperators
variable {A B : Type} [Fintype A] [Encodable A] [DecidableEq A]
variable [Fintype B] [DecidableEq B]
namespace QEC.Coding.BDL26GlobalLookupLinearity
theorem _root_.solution (S : OddScale) (a : Word Bit (ExecutableQ S)) :
    executableSyndrome S (a+executableGlobal S (executableSyndrome S a))=0 :=
  residual_syndrome (executableLinear S) a
end QEC.Coding.BDL26GlobalLookupLinearity
