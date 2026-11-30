-- Prove2me | solution 1 for GlobalTheory.LatticeDensity.density_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:13:21.381457+00:00
-- url     : https://prove2.me/submissions/269f5667-1812-4d32-89c2-901a9a158464

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsScaling
import Definitions.hex_8c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualRealMulRealDualEqOne
import Definitions.hex_85.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsResidueEqZeroIff
import Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureRealValuedLeExp
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibreMassConstOfNormEqOne
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardSumBinaryFormNeZero
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqIdOfIsUnramifiedAt
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldIffNoResidualRoot
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LatticeDensity
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SelfDualLatticeCompare
namespace GlobalTheory.LatticeDensity
theorem _root_.solution {q N η f a u m o cnt : ℝ} {M : ℕ} (hq : 1 < q) (hN : 0 < N)
    (hm : m = N ^ (-(M : ℝ))) (ho : o = N ^ (-(1 / 2 : ℝ))) (hu : u * q = (q - 1) * o)
    (ha : a * q ^ (M * 2) = cnt * m) (hc : cnt * q = (q - 1) * (q ^ (2 * M) - (η * q) ^ M))
    (hf : f * u = a) : f = N ^ ((1 / 2 : ℝ) - (M : ℝ)) * (1 - η ^ M * (q ^ M)⁻¹) := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have h1 : N ^ ((1 / 2 : ℝ) - (M : ℝ)) * o = m := by
    rw [hm, ho, ← Real.rpow_add hN]
    congr 1
    ring
  have ho0 : o ≠ 0 := by rw [ho]; positivity
  have hQ : q ^ M ≠ 0 := pow_ne_zero _ hq0
  rw [mul_comm M 2] at ha
  rw [pow_mul', mul_pow] at hc
  rw [pow_mul'] at ha
  have h2 : q ^ M * (q ^ M)⁻¹ = 1 := mul_inv_cancel₀ hQ
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hq1 ho0) (pow_ne_zero 2 hQ)) ?_
  linear_combination (-f * (q ^ M) ^ 2) * hu + (q * (q ^ M) ^ 2) * hf + q * ha + m * hc -
    (q - 1) * ((q ^ M) ^ 2 - η ^ M * q ^ M) * h1 +
    (q - 1) * o * N ^ ((1 / 2 : ℝ) - (M : ℝ)) * η ^ M * q ^ M * h2
end GlobalTheory.LatticeDensity
