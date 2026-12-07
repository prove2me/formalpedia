-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspHeight.exists_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:20.48162+00:00
-- url     : https://prove2.me/submissions/87225dfe-88fc-4ab3-99af-a7f812b2d5fb

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_18.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnTranslateFd
import Theorems.hex_6f.hex_91.Thm_GlobalTheory_CompanionTheory_CuspHeight_fd_subset_strip
import Theorems.hex_9e.hex_47.Thm_GlobalTheory_CompanionTheory_CuspHeight_norm_lin_le
import Theorems.hex_99.hex_01.Thm_GlobalTheory_CompanionTheory_CuspHeight_Ht_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology Asymptotics
open scoped MatrixGroups ModularForm Modular ENNReal NNReal Pointwise
open ConjAct
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspHeight
namespace GlobalTheory.CompanionTheory.CuspHeight
theorem _root_.solution (σ : SL(2, ℤ)) (k A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ 𝒟,
    ‖((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (σ 1 1 : ℤ)‖ ^ k * Ht (σ • τ) ^ A ≤ C * (1 + τ.im) ^ (k + 2 * A) := by
  set P : ℝ := ((|σ 1 0| + |σ 1 1| : ℤ) : ℝ) with hP
  set Q : ℝ := ((|σ 0 0| + |σ 0 1| : ℤ) : ℝ) with hQ
  have hP0 : 0 ≤ P := by rw [hP]; exact_mod_cast (by positivity : 0 ≤ |σ 1 0| + |σ 1 1|)
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact_mod_cast (by positivity : 0 ≤ |σ 0 0| + |σ 0 1|)
  refine ⟨P ^ k * (2 * (P ^ 2 + Q ^ 2)) ^ A, by positivity, fun τ hτ => ?_⟩
  have hs := fd_subset_strip hτ
  have hy : 0 < τ.im := τ.im_pos
  have h1 := norm_lin_le (σ 1 0) (σ 1 1) τ hs.1 hy
  have h2 := norm_lin_le (σ 0 0) (σ 0 1) τ hs.1 hy
  have hu : 0 ≤ 1 + τ.im := by linarith
  have h3 : Ht (σ • τ) ≤ 2 * (P ^ 2 + Q ^ 2) * (1 + τ.im) ^ 2 := by
    rw [Ht_smul, div_le_iff₀ hy]
    have h4 : ‖((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (σ 1 1 : ℤ)‖ ^ 2 ≤ (P * (1 + τ.im)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h5 : ‖((σ 0 0 : ℤ) : ℂ) * (τ : ℂ) + (σ 0 1 : ℤ)‖ ^ 2 ≤ (Q * (1 + τ.im)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h6 : 0 ≤ (P ^ 2 + Q ^ 2) * (1 + τ.im) ^ 2 := by positivity
    have h7 : 1 ≤ 2 * τ.im := by linarith [hs.2]
    nlinarith
  have h8 : 0 ≤ Ht (σ • τ) := by
    unfold Ht
    have := (σ • τ).im_pos
    positivity
  calc ‖((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (σ 1 1 : ℤ)‖ ^ k * Ht (σ • τ) ^ A
      ≤ (P * (1 + τ.im)) ^ k * (2 * (P ^ 2 + Q ^ 2) * (1 + τ.im) ^ 2) ^ A := by
        gcongr
    _ = _ := by
        rw [mul_pow, mul_pow (2 * (P ^ 2 + Q ^ 2)), ← pow_mul, pow_add]
        ring
end GlobalTheory.CompanionTheory.CuspHeight
