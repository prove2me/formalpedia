-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.frozen_phase_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:19.17417+00:00
-- url     : https://prove2.me/submissions/4749144b-280a-47f7-9237-89746a3201c8

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_a2.hex_99.Thm_UnitaryProducts_PaperProof_Spin_angleAxis_phase_bound
public import Theorems.hex_ef.hex_16.Thm_UnitaryProducts_PaperProof_Spin_continuous_phase_uniform
public import Theorems.hex_01.hex_d6.Thm_UnitaryProducts_PaperProof_Spin_frozen_axis_angle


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
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    (T : ℝ) * ‖evol ((ω * T) • X - θ • Z) (1 / 2) -
      evol (angleAxis (Real.arctan (θ / (ω * T)))) (ω * T / 2)‖ ≤ θ ^ 2 / ω := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [frozen_axis_angle (mul_pos hω ht)]
  have hb := mul_le_mul_of_nonneg_left
    (angleAxis_phase_bound (Real.arctan (θ / (ω * T)))
      (Real.sqrt ((ω * T) ^ 2 + θ ^ 2) / 2) (ω * T / 2)) ht.le
  have hphase := continuous_phase_uniform hω θ hT
  have he : (T : ℝ) * (2 * |Real.sqrt ((ω * T) ^ 2 + θ ^ 2) / 2 - ω * T / 2|) =
      2 * ((T : ℝ) * |Real.sqrt (ω ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - ω * T / 2|) := by
    rw [mul_pow]
    ring
  rw [he] at hb
  calc
    _ ≤ 2 * ((T : ℝ) * |Real.sqrt (ω ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - ω * T / 2|) := hb
    _ ≤ 2 * (θ ^ 2 / (2 * ω)) := mul_le_mul_of_nonneg_left hphase (by norm_num)
    _ = θ ^ 2 / ω := by ring
end UnitaryProducts.PaperProof.Spin
