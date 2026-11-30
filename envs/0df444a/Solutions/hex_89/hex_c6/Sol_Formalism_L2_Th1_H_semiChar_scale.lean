-- Prove2me | solution 1 for Formalism.L2.Th1.H.semiChar_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:09.697364+00:00
-- url     : https://prove2.me/submissions/8cb3513c-99d2-4b2f-9e55-a1488e7a34d6

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_5c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_ScalePairMulMulEq
import Theorems.hex_6b.hex_1c.Thm_Formalism_L2_Th1_H_mul_mem_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.F (scalePair)
namespace Formalism.L2.Th1.H
theorem _root_.solution (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (ω : ℂ) :
    Formalism.L2.Th1.F.semiChar (scalePair L c hc) (c * ω) = Formalism.L2.Th1.F.semiChar L ω := by
  have h : c * ω / 2 ∈ (scalePair L c hc).lattice ↔ ω / 2 ∈ L.lattice := by
    rw [mul_div_assoc, mul_mem_scale]
  unfold Formalism.L2.Th1.F.semiChar
  by_cases h2 : ω / 2 ∈ L.lattice
  · rw [if_pos h2, if_pos (h.mpr h2)]
  · rw [if_neg h2, if_neg (fun h3 => h2 (h.mp h3))]
end Formalism.L2.Th1.H
