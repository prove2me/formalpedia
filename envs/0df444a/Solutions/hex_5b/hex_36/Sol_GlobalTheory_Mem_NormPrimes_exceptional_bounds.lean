-- Prove2me | solution 1 for GlobalTheory.Mem.NormPrimes.exceptional_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:30.162125+00:00
-- url     : https://prove2.me/submissions/1593820c-dad8-4ced-a47f-9d4ec39d887e

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_13.hex_77.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_GlobalBoundRefinements
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsImagQuadIntegers
import Definitions.hex_ce.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberLeAbsDiscrOfFinrankEqTwo
import Definitions.hex_be.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBoundsStatement
import Definitions.hex_4a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimesPrincipalGeneratorStatement
import Definitions.hex_bf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeIdealsCountingBoundsStatement
import Definitions.hex_cd.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLower
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormPrimes
open Formalism.HermitianLattices.GL2PrimeSums
namespace GlobalTheory.Mem.NormPrimes
theorem _root_.solution {cS Q B β : ℝ} (hc : 0 < cS) (hQ : 4 ≤ Q) (hQB : Q ≤ B)
    (h1 : 1 - 1 / (8 * Real.log Q) < β) (h2 : cS / (Q ^ 2 * Real.log Q) ≤ 1 - β) :
    1 / 2 ≤ β ∧ β < 1 ∧ cS / (B ^ 2 * Real.log B) ≤ 1 - β := by
  have hl1 : 1 ≤ Real.log Q := by
    have h1 : Real.log 4 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith
  have hlQB : Real.log Q ≤ Real.log B := Real.log_le_log (by linarith) hQB
  have hQ0 : 0 < Q := by linarith
  have hp : 0 < Q ^ 2 * Real.log Q := mul_pos (by positivity) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have : 1 / (8 * Real.log Q) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · have := div_pos hc hp
    linarith
  · refine le_trans (div_le_div_of_nonneg_left hc.le hp ?_) h2
    exact mul_le_mul (pow_le_pow_left₀ hQ0.le hQB 2) hlQB (by linarith) (by positivity)
end GlobalTheory.Mem.NormPrimes
