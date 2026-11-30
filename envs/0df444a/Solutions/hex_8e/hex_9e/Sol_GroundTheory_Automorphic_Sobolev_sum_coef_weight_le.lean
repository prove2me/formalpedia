-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sum_coef_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:12:50.680007+00:00
-- url     : https://prove2.me/submissions/85b51794-b198-4d8d-8f67-0dd8a1d6c3e3

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Theorems.hex_5f.hex_df.Thm_GroundTheory_Automorphic_Sobolev_coefTerm_le
import Theorems.hex_85.hex_31.Thm_GroundTheory_Automorphic_Sobolev_sum_filter_antidiagonal_pow_le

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
theorem _root_.solution {k P d : ℕ} (hP1 : 1 ≤ P) (hdk : d + k ≤ P) {Ca Ma B L : ℝ}
    (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma) (hB0 : 0 ≤ B) (hL1 : 1 ≤ L) (hML : 2 * Ma ≤ L) (w : ℕ → ℝ)
    (hw : ∀ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
      w (d + ij.2) ≤ B * L ^ (d + ij.2) * ((d + ij.2 : ℕ) : ℝ) ^ (d + ij.2)) :
    ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * w (d + ij.2) ≤
      2 * Ca * Ma * (B * L ^ (P - 1) * (P : ℝ) ^ P) := by
  have hL0 : 0 < L := by linarith
  have hr0 : 0 ≤ Ma / L := div_nonneg hMa hL0.le
  have hr : Ma / L ≤ 1 / 2 := by rw [div_le_iff₀ hL0]; linarith
  have hT : 0 ≤ B * L ^ P * (P : ℝ) ^ P := by positivity
  calc ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * w (d + ij.2)
      ≤ ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
          Ca * (B * L ^ P * (P : ℝ) ^ P) * (Ma / L) ^ ij.1 := by
        refine Finset.sum_le_sum fun ij hij ↦ ?_
        have h1 : ij.1 + ij.2 = k := mem_antidiagonal.1 (Finset.mem_filter.1 hij).1
        have hb := coefTerm_le hB0 hL1 hMa (p := P) (k := k) (i := ij.1) (q := d + ij.2) hP1
          (by omega) (by omega)
        calc (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * w (d + ij.2)
            ≤ (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) *
                (B * L ^ (d + ij.2) * ((d + ij.2 : ℕ) : ℝ) ^ (d + ij.2)) := by
              gcongr; exact hw ij hij
          _ = Ca * ((k.choose ij.1 : ℝ) * (Ma ^ ij.1 * ij.1.factorial) *
                (B * L ^ (d + ij.2) * ((d + ij.2 : ℕ) : ℝ) ^ (d + ij.2))) := by ring
          _ ≤ Ca * (B * L ^ P * (P : ℝ) ^ P * (Ma / L) ^ ij.1) := by gcongr
          _ = _ := by ring
    _ = Ca * (B * L ^ P * (P : ℝ) ^ P) *
          ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1), (Ma / L) ^ ij.1 := by
        rw [Finset.mul_sum]
    _ ≤ Ca * (B * L ^ P * (P : ℝ) ^ P) * (2 * (Ma / L)) := by
        gcongr; exact sum_filter_antidiagonal_pow_le hr0 hr k
    _ = 2 * Ca * Ma * (B * L ^ (P - 1) * (P : ℝ) ^ P) := by
        have hLP : L ^ P = L ^ (P - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hP1]
        rw [hLP]
        field_simp
end GroundTheory.Automorphic.Sobolev
