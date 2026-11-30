-- Prove2me | solution 1 for Formalism.L2.Th1.H.mem_stdLat_fin_four_prod_iff_mem_pow4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:20:27.596787+00:00
-- url     : https://prove2.me/submissions/35f6e51b-8f9c-460b-b5be-8e7c18602bd0

import Definitions.hex_3c.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CommensurableK
import Definitions.hex_83.hex_ef.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RatFourSquares
import Definitions.hex_5c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_ScalePairMulMulEq
import Definitions.hex_04.hex_09.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexEqAbsDetReal
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_67.hex_a4.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexNeZeroOfNsmulMem
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat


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
namespace Formalism.L2.Th1.H
theorem _root_.solution (L : PeriodPair) (n : Type*) (x : Fin 4 × n → ℂ) :
    x ∈ stdLat L (Fin 4 × n) ↔ x ∈ pow4 (stdLat L n) := by
  rw [mem_stdLat]
  show _ ↔ ∀ a, slice a x ∈ stdLat L n
  simp only [mem_stdLat, slice]
  exact ⟨fun h a i => h (a, i), fun h p => h p.1 p.2⟩
end Formalism.L2.Th1.H
