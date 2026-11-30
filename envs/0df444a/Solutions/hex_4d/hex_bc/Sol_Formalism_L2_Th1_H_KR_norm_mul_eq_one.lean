-- Prove2me | solution 1 for Formalism.L2.Th1.H.KR.norm_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:28:43.225061+00:00
-- url     : https://prove2.me/submissions/9bf9f690-3a7f-449e-a269-a007e19abf2c

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_09.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyPhaseQuadratic
import Definitions.hex_ba.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GaussSumEighthPower
import Definitions.hex_66.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_UnitaryEighthOf
import Definitions.hex_04.hex_09.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexEqAbsDetReal
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow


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
open Formalism.L2.Th1.H.KR
namespace Formalism.L2.Th1.H.KR
theorem _root_.solution {l : ℕ} [Fact l.Prime] (ι : ℂ ≃+* ℂ_[l]) (κ c D : ℂ) (hc8 : c ^ 8 = D ^ 4)
    (hκ : ‖ι κ‖ ^ 2 * ‖ι D‖ = 1) : ‖ι (κ * c)‖ = 1 := by
  have h1 : ‖ι c‖ ^ 8 = ‖ι D‖ ^ 4 := by
    rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, hc8]
  have h2 : (‖ι κ‖ * ‖ι c‖) ^ 8 = 1 := by
    rw [mul_pow, h1]
    calc _ = (‖ι κ‖ ^ 2 * ‖ι D‖) ^ 4 := by ring
      _ = 1 := by rw [hκ, one_pow]
  rw [map_mul, norm_mul]
  exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).1 h2
end Formalism.L2.Th1.H.KR
