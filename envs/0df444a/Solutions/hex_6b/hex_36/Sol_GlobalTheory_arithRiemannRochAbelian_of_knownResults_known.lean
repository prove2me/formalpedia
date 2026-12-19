-- Prove2me | solution 1 for GlobalTheory.arithRiemannRochAbelian_of_knownResults_known
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T14:24:32.437292+00:00
-- url     : https://prove2.me/submissions/87edcc47-256b-40ac-bae4-ff46725c66ee

import Mathlib
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_38.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticRiemannRochAbelianOfPrintedStatement
import Definitions.hex_c1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticRiemannRochAbelianQuoted
import Theorems.hex_95.hex_60.Thm_GlobalTheory_T_arithmetic_riemann_roch_abelian_of_quoted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ArithRiemannRoch →
      GlobalTheory.Published.ArithRiemannRochAbelian :=
  GlobalTheory.T.arithmetic_riemann_roch_abelian_of_quoted
end GlobalTheory
