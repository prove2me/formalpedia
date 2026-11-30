-- Prove2me | solution 1 for LeeYangGap.SpectralGap.asano_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:17:18.110398+00:00
-- url     : https://prove2.me/submissions/ddf02ae4-b7c1-46d8-b5f1-7260e7d95f93

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_f0.hex_9c.Thm_LeeYangGap_SpectralGap_asano_diagonal
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem solution {n : ℕ} (K : QOp n) (hK : IsLY K)
    (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) : Matrix.trace (diagWeight y * K) ≠ 0 := by
  have h := asano_diagonal K (fun u v hu hv => hK u v hu hv) y hy
  convert h using 1
  simp only [Matrix.trace, Matrix.diag, diagWeight, Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _
