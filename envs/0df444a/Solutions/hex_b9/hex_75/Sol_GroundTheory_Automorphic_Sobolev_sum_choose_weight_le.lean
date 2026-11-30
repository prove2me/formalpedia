-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sum_choose_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:14:13.003384+00:00
-- url     : https://prove2.me/submissions/3d0f820c-f7b9-4dfc-9bb5-02f6cc201ca9

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_60.hex_d9.Thm_GroundTheory_Automorphic_Sobolev_powMul_bound_le
import Theorems.hex_20.hex_0a.Thm_GroundTheory_Automorphic_Sobolev_sum_antidiagonal_choose_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {j P k : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ antidiagonal j)
    {K B L : ℝ} (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) (hL1 : 1 ≤ L) (hP1 : 1 ≤ P) (w : ℕ → ℝ)
    (hw : ∀ ij ∈ S, w (ij.2 + k) ≤ B * L ^ (ij.2 + k) * ((ij.2 + k : ℕ) : ℝ) ^ (ij.2 + k))
    (hidx : ∀ ij ∈ S, ij.2 + k + 1 ≤ P ∧ ij.2 + k + ij.1 ≤ P) :
    ∑ ij ∈ S, (j.choose ij.1 : ℝ) * (K * (P : ℝ) ^ ij.1) * w (ij.2 + k) ≤
      2 ^ j * K * (B * L ^ (P - 1) * (P : ℝ) ^ P) := by
  have hT : 0 ≤ B * L ^ (P - 1) * (P : ℝ) ^ P := by
    have : (0 : ℝ) ≤ L := by linarith
    positivity
  calc ∑ ij ∈ S, (j.choose ij.1 : ℝ) * (K * (P : ℝ) ^ ij.1) * w (ij.2 + k)
      ≤ ∑ ij ∈ S, (j.choose ij.1 : ℝ) * K * (B * L ^ (P - 1) * (P : ℝ) ^ P) := by
        refine Finset.sum_le_sum fun ij hij ↦ ?_
        obtain ⟨h1, h2⟩ := hidx ij hij
        have hb := powMul_bound_le hB0 hL1 (p := P) (q := ij.2 + k) (i := ij.1) hP1 h1 h2
        have hPi : 0 ≤ (P : ℝ) ^ ij.1 := by positivity
        calc (j.choose ij.1 : ℝ) * (K * (P : ℝ) ^ ij.1) * w (ij.2 + k)
            ≤ (j.choose ij.1 : ℝ) * (K * (P : ℝ) ^ ij.1) *
                (B * L ^ (ij.2 + k) * ((ij.2 + k : ℕ) : ℝ) ^ (ij.2 + k)) := by
              gcongr; exact hw ij hij
          _ = (j.choose ij.1 : ℝ) * K * ((P : ℝ) ^ ij.1 *
                (B * L ^ (ij.2 + k) * ((ij.2 + k : ℕ) : ℝ) ^ (ij.2 + k))) := by ring
          _ ≤ _ := by gcongr
    _ = (∑ ij ∈ S, (j.choose ij.1 : ℝ)) * K * (B * L ^ (P - 1) * (P : ℝ) ^ P) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ 2 ^ j * K * (B * L ^ (P - 1) * (P : ℝ) ^ P) := by
        gcongr
        rw [← sum_antidiagonal_choose_eq j]
        exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity
end GroundTheory.Automorphic.Sobolev
