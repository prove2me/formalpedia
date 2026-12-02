-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.step_power_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:50.438758+00:00
-- url     : https://prove2.me/submissions/db516173-3bd6-4514-8b06-ae30d8228f9b

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_43.hex_bd.Thm_UnitaryProducts_PaperProof_Spin_step_phase_uniform
public import Theorems.hex_5e.hex_43.Thm_UnitaryProducts_PaperProof_Spin_step_phase_axis
public import Theorems.hex_a2.hex_99.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_phase_bound
public import Theorems.hex_06.hex_48.Thm_UnitaryProducts_PaperProof_Spin_evol_nat_mul


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    ∃ C > 0, ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → ∀ T : ℕ, 0 < T →
      (T : ℝ) * ‖step ω (θ / (2 * T)) ^ T -
        evol (angleAxis (stepAngle ω (θ / (2 * T)))) ((T : ℝ) * (ω / 2))‖ ≤
          C * θ ^ 2 := by
  obtain ⟨C, hC, δ, hδ, hphase⟩ := step_phase_uniform hω hω2
  refine ⟨2 * C, by positivity, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro θ hθ T hT
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsmall : |θ / (2 * T)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (T : ℝ))]
    apply (div_le_iff₀ (by positivity)).mpr
    have hθ1 := (lt_min_iff.mp hθ).2
    linarith
  have hc := Real.cos_pos_of_le_one hsmall
  rw [step_phase_axis hω hω2 hc, ← evol_nat_mul]
  have hb := mul_le_mul_of_nonneg_left
    (angleAxis_phase_bound (stepAngle ω (θ / (2 * T)))
      ((T : ℝ) * stepPhase ω (θ / (2 * T))) ((T : ℝ) * (ω / 2))) ht0.le
  have hp := hphase θ (lt_min_iff.mp hθ).1 T hT
  rw [← mul_sub, abs_mul, abs_of_pos ht0] at hb
  calc
    _ ≤ (T : ℝ) * (2 * ((T : ℝ) * |stepPhase ω (θ / (2 * T)) - ω / 2|)) := hb
    _ ≤ (T : ℝ) * (2 * ((T : ℝ) * (C * θ ^ 2 / (T : ℝ) ^ 2))) := by gcongr
    _ = (2 * C) * θ ^ 2 := by field_simp
end UnitaryProducts.PaperProof.Spin
