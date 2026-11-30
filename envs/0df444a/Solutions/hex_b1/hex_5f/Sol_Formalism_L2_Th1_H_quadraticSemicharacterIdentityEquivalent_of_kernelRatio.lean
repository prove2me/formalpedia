-- Prove2me | solution 1 for Formalism.L2.Th1.H.quadraticSemicharacterIdentityEquivalent_of_kernelRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:07:05.442895+00:00
-- url     : https://prove2.me/submissions/8f6839b4-6ecc-4a03-bd59-1f59de9e3019

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_09.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyPhaseQuadratic
import Definitions.hex_ba.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GaussSumEighthPower
import Definitions.hex_66.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_UnitaryEighthOf
import Definitions.hex_04.hex_09.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexEqAbsDetReal
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Theorems.hex_4d.hex_bc.Thm_Formalism_L2_Th1_H_KR_norm_mul_eq_one
import Theorems.hex_de.hex_2c.Thm_Formalism_L2_Th1_H_quadraticSemicharacters_fact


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
theorem _root_.solution (hK : KernelRatio) : quadraticSemicharacterIdentityEquivalent := by
  intro l _ L ι ω₀ lg linv ph hlog hph hTr n _ _ h Λ α β g₀ g₁ D0 D1 hfix hl κ hκ θ hθ hθκ t N hN hlN hNt
    O _ τ γ B' hB
  obtain ⟨c, hc8, hc⟩ := hK L ω₀ n h Λ α β g₀ g₁ D0 D1 hfix
  refine quadraticSemicharacters_fact l L ι ω₀ lg linv ph hlog hph hTr n h Λ α β g₁ D1 hl (κ * c) ?_ θ hθ ?_ t N hN hlN hNt
    O τ γ B' hB
  · exact le_of_eq (KR.norm_mul_eq_one ι κ c _ hc8 hκ)
  · rw [hθκ, hc, smul_smul]
end Formalism.L2.Th1.H
