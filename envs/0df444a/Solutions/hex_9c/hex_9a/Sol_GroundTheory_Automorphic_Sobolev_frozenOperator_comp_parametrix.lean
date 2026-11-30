-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.frozenOperator_comp_parametrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T08:34:19.11956+00:00
-- url     : https://prove2.me/submissions/186ddff5-7b3e-4720-9114-3a232533edea

import Mathlib
import Definitions.hex_0e.hex_02.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticOperators
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Theorems.hex_d2.hex_18.Thm_GroundTheory_Automorphic_Sobolev_parametrixSymbol_hasTemperateGrowth
import Theorems.hex_3c.hex_d7.Thm_GroundTheory_Automorphic_Sobolev_constOp_eq_symb0
import Theorems.hex_5d.hex_e5.Thm_GroundTheory_Automorphic_Sobolev_qNSymb_hasTemperateGrowth
import Theorems.hex_ec.hex_0c.Thm_GroundTheory_Automorphic_Sobolev_rNSymb_hasTemperateGrowth
import Theorems.hex_fa.hex_32.Thm_GroundTheory_Automorphic_Sobolev_parametrixSymbol_mul_inverseSymbolOfOrder
import Theorems.hex_b5.hex_e2.Thm_GroundTheory_Automorphic_Sobolev_fourierMultiplierCLM_one_sub
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {m n : ℕ} (a : Fin n → 𝓢(E, ℂ)) (w : Fin n → Fin m → E) (x₀ : E)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    P0 a w x₀ ∘L Qop a w x₀ μ k = ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) - Rop a w x₀ μ k := by
  rw [Qop, P0, constOp_eq_symb0, fourierMultiplierCLM_compL_fourierMultiplierCLM
    (qNSymb_hasTemperateGrowth _ w μ k) (parametrixSymbol_hasTemperateGrowth _ w), Rop,
    ← fourierMultiplierCLM_one_sub (rNSymb_hasTemperateGrowth _ w μ k)]
  congr 1; ext ξ
  rw [Pi.mul_apply, mul_comm]
  exact parametrixSymbol_mul_inverseSymbolOfOrder _ w hμ k ξ
end GroundTheory.Automorphic.Sobolev
