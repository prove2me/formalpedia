-- Prove2me | solution 1 for GlobalTheory.PMonE.normalize
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T21:39:59.046326+00:00
-- url     : https://prove2.me/submissions/f4e5415a-181a-4272-92a9-e5db94a07c61

import Mathlib
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_94.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowTEqRowS
import Definitions.hex_bc.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWindowRadii
import Definitions.hex_f1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdditiveSystemGeneralLemmaAllOrdersStatement
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusWindowSeriesTermNormLeRowBoundStatement
import Definitions.hex_ac.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormFrobeniusWindowSeriesTermMonoStatement
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WindowSummedRowPowEqAdditiveSystemPowerSumStatement
import Definitions.hex_f8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedRowCoefficientMatricesDetNormStatement
import Definitions.hex_dc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalOfInvMulStatement
import Definitions.hex_3d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardWindowZerosEqIntegralAdditiveSystemStatement
import Definitions.hex_83.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardWindowZerosInnerEqShiftedOuterStatement
import Definitions.hex_79.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPolydiscWindowsSurjectiveBoundsZero
import Theorems.hex_7e.hex_6e.Thm_GlobalTheory_PMonE_coefB_norm
import Theorems.hex_6c.hex_b8.Thm_GlobalTheory_PMonE_gsum_mul_left
import Theorems.hex_d1.hex_fd.Thm_GlobalTheory_T_normal_inv_mul_and_norm_inv_le_one
import Theorems.hex_ae.hex_b6.Thm_GlobalTheory_T_normalizedRowCoefficientMatrices_det_norm
import Theorems.hex_a0.hex_5a.Thm_GlobalTheory_T_windowSummedRow_pow_eq_additiveSystemPowerSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PMonE
open Finset Matrix
namespace GlobalTheory.PMonE
theorem _root_.solution {F : Type} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [PerfectRing F p] {h : ℕ} (ϖ : F) (hϖ : ϖ ≠ 0) (lam π : Fin h → F) (hlam : ∀ j, lam j ≠ 0)
    (hπ : ∀ j, π j ≠ 0) (hanti : Antitone (fun j => ‖lam j‖)) (horth : Orth p lam) (L U : ℕ) (hL : 1 ≤ L)
    (hb : ∀ (r j : Fin h) (n : ℤ), ‖term p ϖ lam π r j n‖ ≤ ‖lam r * π r ^ p ^ (r : ℕ)‖ ∧
      (0 < n → ‖term p ϖ lam π r j n‖ < ‖lam r * π r ^ p ^ (r : ℕ)‖)) :
    ∃ M : ℕ → Matrix (Fin h) (Fin h) F, Normal L M ∧ (M 0).det ≠ 0 ∧
      ∃ Φ : (Fin h → F) → (Fin h → F), (∀ b, (∀ r, ‖b r‖ ≤ ‖lam r * π r ^ p ^ (r : ℕ)‖) → Integral (Φ b)) ∧
        Φ 0 = 0 ∧ ∀ z b, gsum (p ^ h) (L + U) M z = Φ b ↔ ∀ r, rowS p ϖ lam L U (winPt p π L z) r = b r := by
  set B := coefB p ϖ lam π L U with hBdef
  obtain ⟨hB1, hB2⟩ := coefB_norm p ϖ lam π L U hb
  obtain ⟨hdet, hdet0⟩ := GlobalTheory.T.normalizedRowCoefficientMatrices_det_norm F p h ϖ hϖ lam π hlam hπ hanti horth L U
  obtain ⟨hN, hinv⟩ := GlobalTheory.T.normal_inv_mul_and_norm_inv_le_one F (Fin h) L B hB1 hB2 hdet
  have hdne : (B L).det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hdet
    exact zero_ne_one hdet
  have hdu : IsUnit (B L).det := isUnit_iff_ne_zero.2 hdne
  have hc : ∀ r, lam r * π r ^ p ^ (r : ℕ) ≠ 0 := fun r => mul_ne_zero (hlam r) (pow_ne_zero _ (hπ r))
  let nb : (Fin h → F) → (Fin h → F) := fun b r => (b r / (lam r * π r ^ p ^ (r : ℕ))) ^ p ^ (h - (r : ℕ))
  refine ⟨fun n => (B L)⁻¹ * B n, hN, ?_, fun b => (B L)⁻¹ *ᵥ nb b, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero (Matrix.isUnit_nonsing_inv_det (B L) hdu).ne_zero hdet0
  · intro b hbb i
    simp only [Matrix.mulVec, dotProduct]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    rw [norm_mul]
    have h1 : ‖nb b j‖ ≤ 1 := by
      simp only [nb]
      rw [norm_pow, norm_div]
      exact pow_le_one₀ (div_nonneg (norm_nonneg _) (norm_nonneg _))
        ((div_le_one (norm_pos_iff.2 (hc j))).2 (hbb j))
    exact mul_le_one₀ (hinv i j) (norm_nonneg _) h1
  · have : nb 0 = 0 := by
      funext r
      simp only [nb, Pi.zero_apply, zero_div]
      exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    simp only [this, Matrix.mulVec_zero]
  · intro z b
    rw [gsum_mul_left]
    constructor
    · intro H r
      have H2 : gsum (p ^ h) (L + U) B z = nb b := by
        have := congrArg (fun v => B L *ᵥ v) H
        simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdu, Matrix.one_mulVec] using this
      have H3 := congrFun H2 r
      rw [← GlobalTheory.T.windowSummedRow_pow_eq_additiveSystemPowerSum F p h ϖ lam π L U hL z r] at H3
      have H4 := (iterateFrobenius_inj F p (h - (r : ℕ))).eq_iff.1 (by simpa [iterateFrobenius_def] using H3)
      exact (div_left_inj' (hc r)).1 H4
    · intro H
      have H2 : gsum (p ^ h) (L + U) B z = nb b := by
        funext r
        rw [← GlobalTheory.T.windowSummedRow_pow_eq_additiveSystemPowerSum F p h ϖ lam π L U hL z r, H r]
      rw [H2]
end GlobalTheory.PMonE
