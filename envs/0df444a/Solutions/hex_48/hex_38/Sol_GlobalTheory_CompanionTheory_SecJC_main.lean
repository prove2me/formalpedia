-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecJC.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:37:21.419542+00:00
-- url     : https://prove2.me/submissions/9c2a28c0-d21d-41e4-b0ac-25cd71ece920

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
import Definitions.hex_9a.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesZero
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Theorems.hex_7f.hex_89.Thm_GlobalTheory_CompanionTheory_SecJC_norm_ph
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_CompanionTheory_SecJC_measurable_secI
import Theorems.hex_b3.hex_2a.Thm_GlobalTheory_CompanionTheory_SecJC_inn_eq_innB
import Theorems.hex_e6.hex_20.Thm_GlobalTheory_CompanionTheory_SecJC_ae_good
import Theorems.hex_9e.hex_8c.Thm_GlobalTheory_CompanionTheory_SchwartzTranslateC_exists_rightTranslate
import Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecJC
namespace GlobalTheory.CompanionTheory.SecJC
theorem _root_.solution : IbpBound → MajScaled → SecJ := by
  intro hI hM k _ Ψ g
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.CompanionTheory.SchwartzTranslateC.exists_rightTranslate g Ψ
  obtain ⟨N, hN⟩ := hM 1 one_pos
  obtain ⟨C₁, hC₁⟩ := hN N le_rfl
  have hint := (hC₁ 1 1 one_ne_zero one_ne_zero).1
  obtain ⟨C, hC⟩ := hI N
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n ≤ 2 * N, ∀ X : E5,
      (1 + ‖X‖) ^ (2 * N + 20) * ‖iteratedFDeriv ℝ n Φ X‖ ≤ B :=
    ⟨_, fun n hn X => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (2 * N + 20, 2 * N)) le_rfl hn Φ X⟩
  refine Integrable.mono' (hint.const_mul (C * B)) (measurable_secI k Ψ g).aestronglyMeasurable ?_
  filter_upwards [ae_good] with p hp
  obtain ⟨hd, ht⟩ := hp
  have hbd : ‖innB Φ p.1 p.2 1 1‖ ≤ C * B * jm N p.1 p.2 1 1 :=
    hC Φ B (Φ.smooth ⊤) hB p.1 p.2 1 1 hd ht one_ne_zero
  have hn : ‖(((‖(Matrix.of p.1).det‖ ^ (-(2 : ℝ)) : ℝ)) : ℂ)‖ = (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _)]
    norm_cast
  have hD : 0 ≤ (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ := by positivity
  unfold secI
  rw [norm_mul, norm_mul, norm_mul, norm_ph _ ht, norm_ph _ hd, hn, mul_one, mul_one,
    inn_eq_innB Ψ g Φ hΦ]
  calc ‖innB Φ p.1 p.2 1 1‖ * (‖(Matrix.of p.1).det‖ ^ 2)⁻¹
      ≤ C * B * jm N p.1 p.2 1 1 * (‖(Matrix.of p.1).det‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hbd hD
    _ = C * B * ((‖(Matrix.of p.1).det‖ ^ 2)⁻¹ * jm N p.1 p.2 1 1) := by ring
end GlobalTheory.CompanionTheory.SecJC
