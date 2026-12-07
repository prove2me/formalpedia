-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.real_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:00.565758+00:00
-- url     : https://prove2.me/submissions/b5dc0faf-87b6-480e-a7bd-26681a821cdd

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_91.hex_20.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_pow_mul_exp_le
import Theorems.hex_00.hex_3a.Thm_GroundTheory_Automorphic_GL2Classical_sqrt_zpow_eq_rpow
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
open UpperHalfPlane Asymptotics
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution {F : ℍ → ℂ} {k : ℤ} {c C₁ : ℝ} (hc : 0 < c)
    (hO : F =O[atImInfty] fun τ => Real.exp (-c * τ.im))
    (hC : ∀ τ : ℍ, ‖F τ‖ ≤ C₁ / τ.im ^ ((k : ℝ) / 2)) (M : ℕ) :
    ∃ C : ℝ, ∀ z : ℍ, 1 ≤ z.im → Real.sqrt z.im ^ k * ‖F z‖ ≤ C * (z.im⁻¹) ^ M := by
  obtain ⟨D0, hD0⟩ := hO.bound
  rw [atImInfty, eventually_comap, eventually_atTop] at hD0
  obtain ⟨A₀, hA⟩ := hD0
  set A := max A₀ 1 with hAdef
  have hA1 : 1 ≤ A := le_max_right _ _
  obtain ⟨K, hK0, hK⟩ := pow_mul_exp_le c hc (k.natAbs + M)
  refine ⟨|D0| * K + |C₁| * A ^ M, fun z hz => ?_⟩
  have hy : 0 < z.im := z.im_pos
  have hsq1 : 1 ≤ Real.sqrt z.im := Real.one_le_sqrt.2 hz
  have hsq0 : 0 < Real.sqrt z.im ^ k := zpow_pos (by linarith) _
  have hinv : 0 ≤ (z.im⁻¹) ^ M := by positivity
  rcases le_total A z.im with h1 | h1
  · have h2 := hA z.im ((le_max_left _ _).trans h1) z rfl
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    have h4 : Real.sqrt z.im ≤ z.im := by
      rw [Real.sqrt_le_iff]; exact ⟨hy.le, by nlinarith⟩
    have h3 : Real.sqrt z.im ^ k ≤ z.im ^ k.natAbs := by
      calc Real.sqrt z.im ^ k ≤ Real.sqrt z.im ^ ((k.natAbs : ℕ) : ℤ) :=
            zpow_le_zpow_right₀ hsq1 (by omega)
        _ = Real.sqrt z.im ^ k.natAbs := zpow_natCast _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 _
    have h5 : ‖F z‖ ≤ |D0| * Real.exp (-c * z.im) :=
      h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    calc Real.sqrt z.im ^ k * ‖F z‖ ≤ z.im ^ k.natAbs * (|D0| * Real.exp (-c * z.im)) :=
          mul_le_mul h3 h5 (norm_nonneg _) (by positivity)
      _ = |D0| * (z.im ^ (k.natAbs + M) * Real.exp (-c * z.im)) * (z.im⁻¹) ^ M := by
          rw [pow_add, inv_pow]; field_simp
      _ ≤ |D0| * K * (z.im⁻¹) ^ M := by
          gcongr
          exact hK _ hy.le
      _ ≤ _ := by
          gcongr
          have : 0 ≤ |C₁| * A ^ M := by positivity
          linarith
  · have h2 : Real.sqrt z.im ^ k * ‖F z‖ ≤ C₁ := by
      rw [sqrt_zpow_eq_rpow hy]
      have hp : 0 < z.im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hy _
      calc z.im ^ ((k : ℝ) / 2) * ‖F z‖ ≤ z.im ^ ((k : ℝ) / 2) * (C₁ / z.im ^ ((k : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hC z) hp.le
        _ = C₁ := by field_simp
    have h3 : 1 ≤ A ^ M * (z.im⁻¹) ^ M := by
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [← div_eq_mul_inv]; exact (one_le_div hy).2 h1)
    have h4 : 0 ≤ |D0| * K * (z.im⁻¹) ^ M := by positivity
    calc _ ≤ C₁ := h2
      _ ≤ |C₁| := le_abs_self _
      _ ≤ |C₁| * (A ^ M * (z.im⁻¹) ^ M) := le_mul_of_one_le_right (abs_nonneg _) h3
      _ ≤ _ := by rw [add_mul]; linarith [mul_assoc |C₁| (A ^ M) ((z.im⁻¹) ^ M)]
end GlobalTheory.CompanionTheory.NewformLiftDecay
