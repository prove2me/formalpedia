-- Prove2me | solution 2 for QEC.Coding.f256SelectedCoordinates_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T11:54:27.809044+00:00
-- url     : https://prove2.me/submissions/3bed0c32-afa4-4c0b-b654-1a2af1854aa6

import Definitions.hex_c6.hex_a3.Def_QEC_Coding_FiniteFieldMultiplication_MultiplicationEmbedding
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
import Definitions.hex_e7.hex_8d.Def_QEC_Coding_FiniteFieldMultiplication_Selector
import Theorems.hex_87.hex_fb.Thm_QEC_Coding_f256SelectorQ0_mem_selectedCoordinates

set_option autoImplicit false
open QEC QEC.Coding
namespace QEC.Coding
theorem _root_.solution : f256SelectedCoordinates.Nonempty :=
  ⟨f256SelectorQ0, f256SelectorQ0_mem_selectedCoordinates⟩
end QEC.Coding
