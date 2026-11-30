-- Prove2me | solution 1 for GlobalTheory.T.typePrime_sizes_le_budget_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:46:14.031306+00:00
-- url     : https://prove2.me/submissions/8d824ab2-8584-4a32-9f3e-cea7a937d9fd

import Mathlib
import Definitions.hex_09.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeSizesLeBudgetFamily
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_2c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePrimeSizesLeBudgetFamilyStatement
import Theorems.hex_b3.hex_ca.Thm_GlobalTheory_TypeSize_typePrimeSizeBound_of_eps_lt_one_div_fiftyTwo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → DGamSize Fm → ∀ Cd : ℝ, ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.TypePrimeSizeBound (Fm.D x i) (Fm.L x i) Fm.cX.err Cd C := by
  first | exact @GlobalTheory.TypeSize.typePrimeSizeBound_of_eps_lt_one_div_fiftyTwo | exact GlobalTheory.TypeSize.typePrimeSizeBound_of_eps_lt_one_div_fiftyTwo | (intros; apply GlobalTheory.TypeSize.typePrimeSizeBound_of_eps_lt_one_div_fiftyTwo <;> assumption)
end _root_.GlobalTheory.T
