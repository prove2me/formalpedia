-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_resolvent_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:11:03.453154+00:00
-- url     : https://prove2.me/submissions/308abf59-740f-438f-b62a-6f36f7005789

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_6c.hex_9c.Thm_UnitaryProducts_PaperProof_chord_norm_sq
public import Theorems.hex_06.hex_ed.Thm_UnitaryProducts_PaperProof_chord_radius_lower
public import Theorems.hex_a3.hex_07.Thm_UnitaryProducts_PaperProof_radius_pos
public import Theorems.hex_4b.hex_24.Thm_UnitaryProducts_PaperProof_radius_substitution
public import Theorems.hex_d8.hex_e9.Thm_UnitaryProducts_Prose_isGreatest_inv_chord_phase_radius
public import Theorems.hex_15.hex_c0.Thm_UnitaryProducts_Prose_isGreatest_norm_walkLogResolvent
public import Theorems.hex_cc.hex_0c.Thm_UnitaryProducts_Prose_norm_chord_endpoint_eq_sqrt
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image
public import Theorems.hex_c1.hex_05.Thm_UnitaryProducts_spectrum_evol_one_subset_slitPlane
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_93.hex_70.Thm_UnitaryProducts_walkLogDenom_pos
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hHs : ‖H‖ ≤ w / 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖walkLogResolvent (evol H 1) u‖ ≤
      (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹ := by
  have hw0 : 0 ≤ w := by linarith [(norm_nonneg _).trans hHs]
  have hc0 : -1 < Real.cos (w / 2) := by
    simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith : 0 ≤ w / 2) le_rfl (by linarith : w / 2 < π)
  letI : IsStarNormal (evol H 1) := ⟨by
    change star (evol H 1) * evol H 1 = evol H 1 * star (evol H 1)
    rw [star_evol_mul_self hH 1, mul_eq_one_comm.mpr (star_evol_mul_self hH 1)]⟩
  have hcut : spectrum ℂ (evol H 1) ⊆ Complex.slitPlane :=
    spectrum_evol_one_subset_slitPlane hH (by linarith)
  -- Normality gives the spectral maximum. On the phase interval, the
  -- squared chord decreases with the absolute angle, as in the display.
  have hmax : IsGreatest
      ((fun φ : ℝ ↦ ‖(1 + u • (Complex.exp ((φ : ℂ) * I) - 1))⁻¹‖) ''
        Icc (-w / 2) (w / 2))
      (1 / ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖) := by
    refine ⟨(isGreatest_inv_chord_phase_radius hw0 hw hu).1, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    have hφabs : |φ| ≤ w / 2 := abs_le.mpr ⟨by linarith [hφ.1], hφ.2⟩
    have hnegative : |(-φ)| ≤ w / 2 := by simpa only [abs_neg] using hφabs
    have hm := chord_radius_lower hw hnegative hu
    rw [← chord_norm_sq (-φ) u] at hm
    have heφ : -I * ((-φ : ℝ) : ℂ) = (φ : ℂ) * I := by push_cast; ring
    rw [heφ] at hm
    have hew : ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖ ^ 2 =
        radius w (2 * u - 1) := by
      rw [norm_chord_endpoint_eq_sqrt, radius_substitution,
        Real.sq_sqrt (radius_pos hw0 hw _).le]
    have hnorm : ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖ ≤
        ‖1 + u • (Complex.exp ((φ : ℂ) * I) - 1)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hew]
      exact hm
    have hpos : 0 < ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖ := by
      rw [norm_chord_endpoint_eq_sqrt]
      exact Real.sqrt_pos.mpr (walkLogDenom_pos (t := u) hc0 (Real.cos_le_one _))
    simpa only [norm_inv, one_div] using one_div_le_one_div_of_le hpos hnorm
  obtain ⟨z, hz, hez⟩ := (isGreatest_norm_walkLogResolvent (evol H 1) hcut hu).1
  rw [← hez]
  rw [spectrum_evol_image hH] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hθnorm : |θ| ≤ w / 2 := by
    simpa only [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hθ).trans hHs
  have hp : Complex.exp (-I * (θ : ℂ)) = Complex.exp (((-θ : ℝ) : ℂ) * I) := by
    congr 1
    push_cast
    ring
  dsimp only at ⊢
  rw [hp]
  have hb := hmax.2 ⟨-θ, by constructor <;> linarith [(abs_le.mp hθnorm).1,
    (abs_le.mp hθnorm).2], rfl⟩
  simpa only [norm_chord_endpoint_eq_sqrt, one_div] using hb
end UnitaryProducts.PaperProof
