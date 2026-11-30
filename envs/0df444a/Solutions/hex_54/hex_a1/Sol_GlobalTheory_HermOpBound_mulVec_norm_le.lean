-- Prove2me | solution 1 for GlobalTheory.HermOpBound.mulVec_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:36:54.573728+00:00
-- url     : https://prove2.me/submissions/9394cdbd-6475-4cfe-9e17-24e4c99ac265

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
import Theorems.hex_94.hex_b2.Thm_GlobalTheory_HermOpBound_c_nonneg
import Theorems.hex_27.hex_fc.Thm_GlobalTheory_HermOpBound_entry_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound
namespace GlobalTheory.HermOpBound
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hM : M.IsHermitian)
    (hQ : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re ∧ (star v ⬝ᵥ M *ᵥ v).re ≤ c * ‖v‖ ^ 2)
    (x : Fin n → ℂ) : ‖M *ᵥ x‖ ≤ 4 * n * c * ‖x‖ := by
  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨a⟩⟩
  · have hn : n = 0 := by
      rcases n with _ | n
      · rfl
      · exact (h.false 0).elim
    have : M *ᵥ x = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; simp [hn]
  · have hc := c_nonneg M c hQ a
    have hx := norm_nonneg x
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    calc ‖(M *ᵥ x) i‖ = ‖∑ j, M i j * x j‖ := rfl
      _ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, 2 * c * ‖x‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul (entry_bound M c hM hQ i j) (norm_le_pi_norm x j) (norm_nonneg _) (by linarith)
      _ = n * (2 * c * ‖x‖) := by simp
      _ ≤ 4 * n * c * ‖x‖ := by
          have : (0:ℝ) ≤ n := by positivity
          nlinarith [mul_nonneg (mul_nonneg this hc) hx]
end GlobalTheory.HermOpBound
