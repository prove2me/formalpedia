-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.enorm_chF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:58:32.642019+00:00
-- url     : https://prove2.me/submissions/270f36fc-c6e9-4f18-b074-2b8707896cb7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution {c : Fˣ →* ℂˣ} (hc : ∀ x, ‖((c x : ℂˣ) : ℂ)‖ = 1) (s : ℂ) (t : F) :
    ‖chF c s t‖ₑ = ePow s.re t := by 
  by_cases ht : t = 0
  · simp [chF, ePow, ht]
  · have ht_ne : modulus t ≠ 0 := fun h0 => by
      have h1 : modulus t * modulus t⁻¹ = 1 := by rw [← modulus_mul, mul_inv_cancel₀ ht, modulus_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have ht_pos : (0 : ℝ) < (modulus t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
    simp only [chF, ePow, ht, dif_neg, if_false, not_false_eq_true, mp, Units.val_mk0,
      enorm_eq_nnnorm, ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
    congr 1
    ext
    simp [norm_mul, hc, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
