-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.brickwork_design_depth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:05.929125+00:00
-- url     : https://prove2.me/submissions/979bf8f1-77ef-40c5-92b0-7849c19747b6

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Theorems.hex_05.hex_05.Thm_BrickworkPorterThomas_Convergence_twirl_gap_contraction
import Theorems.hex_ef.hex_4b.Thm_BrickworkPorterThomas_Convergence_designError_le_opNorm
open BrickworkPorterThomas.Convergence
namespace BPT_F5
lemma pow_le_exp (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    (1 - δ) ^ m ≤ Real.exp (-(δ * m)) := by
  have h1 : 1 - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ); linarith
  calc (1 - δ) ^ m ≤ Real.exp (-δ) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp (-(δ * m)) := by rw [← Real.exp_nat_mul]; ring_nf
end BPT_F5
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (M k l : ℕ) (ε : ℝ), 1 ≤ M → 1 ≤ k → 0 < ε → ε < 1 →
      C * (((2 * M : ℕ) : ℝ) * k + Real.log (1 / ε)) ≤ l →
      IsApproxDesign (circuitLaw M l) k ε := by
  refine ⟨2 ^ 55, by positivity, ?_⟩
  intro M k l ε hM hk hε0 hε1 hl
  unfold IsApproxDesign
  set δ : ℝ := 1 / (2 : ℝ) ^ 53 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have h1 := designError_le_opNorm (2 * M) k (circuitLaw M l)
  have h2 := twirl_gap_contraction M l k hM
  have hexp := BPT_F5.pow_le_exp δ hδ0.le hδ1 (l / 2)
  set T := ‖Matrix.toEuclideanCLM (n := (Fin k → Bits (2 * M)) × (Fin k → Bits (2 * M))) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff (circuitLaw M l) k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw (2 * M)) k xy.1 xy.2 ab.1 ab.2)‖
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hMk : (1 : ℝ) ≤ (M : ℝ) * k := by
    have : (1 : ℕ) ≤ M * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  have hl2 : (l : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) + 1 := by
    have : l ≤ 2 * (l / 2) + 1 := by omega
    exact_mod_cast this
  have hcast : (((2 * M : ℕ) : ℝ)) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast] at hl
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : (2 * M * k : ℝ) * Real.log 2 - δ * ((l / 2 : ℕ) : ℝ) ≤ Real.log ε := by
    have hC : δ * 2 ^ 55 = 4 := by rw [hδ]; norm_num
    have hlogε : Real.log ε = - Real.log (1 / ε) := by rw [one_div, Real.log_inv]; ring
    rw [hlogε]
    nlinarith [mul_le_mul_of_nonneg_left hl hδ0.le, mul_le_mul_of_nonneg_left hl2 hδ0.le]
  have hpow : (2 : ℝ) ^ (2 * M * k) = Real.exp ((2 * M * k : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
  calc designError (circuitLaw M l) k ≤ (2 : ℝ) ^ (2 * M * k) * T := h1
    _ ≤ (2 : ℝ) ^ (2 * M * k) * (1 - δ) ^ (l / 2) := by gcongr
    _ ≤ (2 : ℝ) ^ (2 * M * k) * Real.exp (-(δ * ((l / 2 : ℕ) : ℝ))) := by gcongr
    _ = Real.exp ((2 * M * k : ℝ) * Real.log 2 - δ * ((l / 2 : ℕ) : ℝ)) := by
        rw [hpow, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr key
    _ = ε := Real.exp_log hε0
