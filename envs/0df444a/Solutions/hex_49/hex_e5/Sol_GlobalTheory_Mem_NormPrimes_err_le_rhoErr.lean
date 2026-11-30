-- Prove2me | solution 1 for GlobalTheory.Mem.NormPrimes.err_le_rhoErr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:27.370503+00:00
-- url     : https://prove2.me/submissions/2cc79659-37a9-41cf-8185-6e2e183cd15b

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
theorem _root_.solution {CA c₃ Q B Y : ℝ} (hCA : 0 < CA) (hc : 0 < c₃) (hQ : 1 < Q) (hQB : Q ≤ B)
    (hY : 1 ≤ Y) :
    CA * (Real.exp (-c₃ * Real.log Y / Real.log Q) + Real.exp (-Real.sqrt (c₃ * Real.log Y / 2))) ≤
      rhoErr CA (min c₃ (Real.sqrt (c₃ / 2))) B Y := by
  have hL : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlQ : 0 < Real.log Q := Real.log_pos hQ
  have hlQB : Real.log Q ≤ Real.log B := Real.log_le_log (by linarith) hQB
  have hm0 : 0 ≤ min c₃ (Real.sqrt (c₃ / 2)) := le_min hc.le (Real.sqrt_nonneg _)
  unfold rhoErr
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCA.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCA.le)
  · rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div₀ (mul_nonneg hc.le hL) (mul_le_mul_of_nonneg_right (min_le_left _ _) hL)
      hlQ hlQB
  · rw [neg_mul, neg_le_neg_iff, show c₃ * Real.log Y / 2 = c₃ / 2 * Real.log Y by ring,
      Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
end GlobalTheory.Mem.NormPrimes
