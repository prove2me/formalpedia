-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_3_9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T13:50:59.995321+00:00
-- url     : https://prove2.me/submissions/06e600d1-ac01-4471-a686-97dcc1c6b805

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_c9.hex_ec.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part09

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution :
    sourceTripleCoefficient 2 3 9 = cubicGateCoefficient 2 3 9 := by
  decide
end QEC.Coding.Why24AppendixANF
