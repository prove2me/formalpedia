-- Prove2me | solution 1 for V7.knownParameterAboveTwoOptimality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:21:12.059128+00:00
-- url     : https://prove2.me/submissions/0c2af6ce-343d-4fc1-a0d3-7e0d57076dfb

import Definitions.hex_50.hex_72.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UpperTheorem
import Definitions.hex_94.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5F_Optimality
import Theorems.hex_99.hex_7b.Thm_V7_Stage5AboveTwoLowerS5F_knownParameterAboveTwoUpper
import Theorems.hex_0d.hex_48.Thm_V7_knownParameterAboveTwoLower
import Theorems.hex_e4.hex_96.Thm_V7_knownParameterAboveTwoUpper


set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution :
    KnownParameterAboveTwoOptimalityStatement :=
  ⟨knownParameterAboveTwoUpper, knownParameterAboveTwoLower⟩
end V7
