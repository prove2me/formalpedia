-- Prove2me | solution 1 for GlobalTheory.T.small_bound_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:57:26.804769+00:00
-- url     : https://prove2.me/submissions/f3ed5a00-c908-46d6-9627-707364853caa

import Mathlib
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialLattices
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Definitions.hex_e6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialLatticesStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_a9.hex_fc.Thm_GlobalTheory_SmallSpan_smallSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.BigOn.Exp.TupLe.SmallSt := by
  first | exact @GlobalTheory.SmallSpan.smallSt | exact GlobalTheory.SmallSpan.smallSt | (intros; apply GlobalTheory.SmallSpan.smallSt <;> assumption)
end _root_.GlobalTheory.T
