-- Prove2me | solution 1 for GlobalTheory.T.leastSize_pow_mul_sqrt_absNorm_le_prod_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:30.32263+00:00
-- url     : https://prove2.me/submissions/e6708770-c563-4833-b3aa-105ec3d1c503

import Mathlib
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeastSizePowMulSqrtAbsNormLeProdNorms
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_ff.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeastSizePowMulSqrtAbsNormLeProdNormsStatement
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_LineBound_least_pow_mul_sqrt_absNorm_le_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S GlobalTheory.Count Formalism.REAL Formalism.HN
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA) (𝔪 : Ideal (𝓞 I.E)), 𝔪 ≠ ⊥ → ∀ w ∈ 𝔪 • lamX I x, w ≠ 0 → least I x ^ I.f * Real.sqrt (Ideal.absNorm 𝔪) ≤ ∏ v, Real.sqrt (∑ i, ‖(uMat (x.1 v)⁻¹ *ᵥ ((I.P v)⁻¹ *ᵥ fun j => I.φ v (w j))) i‖ ^ 2) := by
  first | exact @GlobalTheory.LineBound.least_pow_mul_sqrt_absNorm_le_prod | exact GlobalTheory.LineBound.least_pow_mul_sqrt_absNorm_le_prod | (intros; apply GlobalTheory.LineBound.least_pow_mul_sqrt_absNorm_le_prod <;> assumption)
end _root_.GlobalTheory.T
