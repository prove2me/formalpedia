-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma42_residual_noise_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:25:26.696763+00:00
-- url     : https://prove2.me/submissions/7e73c547-7bf1-48b3-9449-907820714644

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_70.hex_59.Thm_QuantumOnePCA369_PauliPCA_lemma42_compressed_noise_opnorm
import Theorems.hex_07.hex_ff.Thm_QuantumOnePCA369_PauliPCA_residual_noise_opnorm_sq
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.RN2aux
open QuantumOnePCA369.PauliPCA
theorem sq_bound {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ)
    (hlam : 0 ≤ lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hσ : (lam • vecMulVec v (star v) + ν + ξ).IsHermitian) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d)
    (hTop : IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k) :
    ‖(1 - P) * ν‖ ^ 2 ≤ ν.trace.re ^ 2 / k + 2 * ν.trace.re * ‖ξ‖ := by
  have hPh : P.IsHermitian := hTop.1.2
  have h1 := residual_noise_opnorm_sq ν P hν hPh
  have h2 := lemma42_compressed_noise_opnorm lam v ν ξ P hlam hν hξ hσ k hk1 hk hTop
  have htr : 0 ≤ ν.trace.re := (Complex.nonneg_iff.1 hν.trace_nonneg).1
  calc ‖(1 - P) * ν‖ ^ 2 ≤ ν.trace.re * ‖(1 - P) * ν * (1 - P)‖ := h1
    _ ≤ ν.trace.re * (ν.trace.re / k + 2 * ‖ξ‖) := mul_le_mul_of_nonneg_left h2 htr
    _ = ν.trace.re ^ 2 / k + 2 * ν.trace.re * ‖ξ‖ := by ring
end QuantumOnePCA369.PauliPCA.RN2aux
open Matrix QuantumOnePCA369.PauliPCA in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), 0 ≤ lam → ν.PosSemidef → ξ.IsHermitian → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → ‖(1 - P) * ν‖ ^ 2 ≤ ν.trace.re ^ 2 / k + 2 * ν.trace.re * ‖ξ‖ := by
  intro d lam v ν ξ P hlam hν hξ hσ k hk1 hk hTop
  exact QuantumOnePCA369.PauliPCA.RN2aux.sq_bound lam v ν ξ P hlam hν hξ hσ k hk1 hk hTop
