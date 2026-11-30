-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InvGammaStrip.norm_inv_Gamma_le_reflect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:19.364094+00:00
-- url     : https://prove2.me/submissions/7962e4fb-7816-4b8b-b948-e592722d521c

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthGamma
import Definitions.hex_f1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DigammaBoundVerticalStrip
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInvGammaLeReflect
import Theorems.hex_fb.hex_2d.Thm_GlobalTheory_CompanionTheory_DigammaStrip_norm_sin_le_exp
import Theorems.hex_58.hex_62.Thm_PI_EF_norm_Gamma_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Set
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvGammaStrip
namespace GlobalTheory.CompanionTheory.InvGammaStrip
theorem _root_.solution {z : ℂ} (hre : z.re < 1) (him : z.im ≠ 0) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.Gamma (1 - z.re) * Real.exp (π * |z.im|) / π := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsin : Complex.sin (π * z) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have h := congrArg Complex.im hk
    simp [Real.pi_ne_zero] at h
    exact him h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero fun m h => him (by rw [h]; simp)
  have hinv : (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (π * z) / π := by
    have h6 : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (π * z) = π := by
      rw [Complex.Gamma_mul_Gamma_one_sub, div_mul_cancel₀ _ hsin]
    refine eq_div_of_mul_eq hpi ?_
    rw [inv_mul_eq_iff_eq_mul₀ hG]
    linear_combination -h6
  have h1 : ‖Complex.Gamma (1 - z)‖ ≤ Real.Gamma (1 - z.re) := by
    have := PI.EF.norm_Gamma_le (w := 1 - z) (by simp; linarith)
    simpa using this
  have h2 : ‖Complex.sin (π * z)‖ ≤ Real.exp (π * |z.im|) := by
    refine (GlobalTheory.CompanionTheory.DigammaStrip.norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
end GlobalTheory.CompanionTheory.InvGammaStrip
