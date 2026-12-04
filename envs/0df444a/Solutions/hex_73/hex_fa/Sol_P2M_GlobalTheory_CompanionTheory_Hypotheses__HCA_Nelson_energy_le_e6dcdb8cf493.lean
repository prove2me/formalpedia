-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_energy_le_e6dcdb8cf493
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:08:15.376625+00:00
-- url     : https://prove2.me/submissions/a75ebd8d-60be-4168-80ef-2588144d0a1d

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
theorem _root_.solution (X : Fin d → Module.End ℂ M) (a : ℝ)
    (hs : ∀ i u v, |(⟪X i u, v⟫_ℂ + ⟪u, X i v⟫_ℂ).re| ≤ a * ‖u‖ * ‖v‖) (x : M) :
    ∑ i, ‖X i x‖ ^ 2 ≤ ‖(∑ i, X i * X i) x‖ * ‖x‖ + a * (∑ i, ‖X i x‖) * ‖x‖ := by
  have hi : ∀ i, ‖X i x‖ ^ 2 ≤ -(⟪x, (X i * X i) x⟫_ℂ).re + a * ‖X i x‖ * ‖x‖ := by
    intro i
    have h := le_trans (le_abs_self _) (hs i x (X i x))
    have h1 : (⟪X i x, X i x⟫_ℂ).re = ‖X i x‖ ^ 2 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
    rw [Complex.add_re, h1] at h
    rw [Module.End.mul_apply]
    nlinarith [h]
  have hsum : -(⟪x, (∑ i, X i * X i) x⟫_ℂ).re = ∑ i, -(⟪x, (X i * X i) x⟫_ℂ).re := by
    rw [LinearMap.sum_apply, inner_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  have hre : -(⟪x, (∑ i, X i * X i) x⟫_ℂ).re ≤ ‖(∑ i, X i * X i) x‖ * ‖x‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ) (-x) ((∑ i, X i * X i) x)
    rw [inner_neg_left, map_neg, norm_neg, RCLike.re_to_complex] at h
    linarith [mul_comm ‖x‖ ‖(∑ i, X i * X i) x‖]
  calc ∑ i, ‖X i x‖ ^ 2 ≤ ∑ i, (-(⟪x, (X i * X i) x⟫_ℂ).re + a * ‖X i x‖ * ‖x‖) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = -(⟪x, (∑ i, X i * X i) x⟫_ℂ).re + a * (∑ i, ‖X i x‖) * ‖x‖ := by
      rw [Finset.sum_add_distrib, hsum, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by linarith [hre]
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
