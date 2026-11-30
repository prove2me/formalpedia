-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.tNeg_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:51:15.152579+00:00
-- url     : https://prove2.me/submissions/af93bdbd-5e88-4bae-bb62-70e222ec0c92

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_06.hex_49.Thm_GroundTheory_PAdicHodge_Laurent_tNeg_eq_zero
import Theorems.hex_e3.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_of_support_le
import Theorems.hex_6b.hex_91.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le_of_support_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_aa.hex_69.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_trunc_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hr : 0 < r) (hc : ConvergesAt t r) (hμ : gaussNorm t r ≤ μ) {ρ : ℝ}
    (hρ : r ≤ ρ) : ConvergesAt (tNeg t) ρ ∧ gaussNorm (tNeg t) ρ ≤ μ := by
  have hsupp : ∀ n, (-1 : ℤ) < n → tNeg t n = 0 := fun n hn => tNeg_eq_zero t hn
  have hcr : ConvergesAt (tNeg t) r := hc.trunc hr _
  refine ⟨hcr.of_support_le hsupp hr hρ, ?_⟩
  refine (gaussNorm_le_of_support_le hsupp hcr hr hρ).trans ?_
  have h1 : 1 ≤ ρ / r := by rw [le_div_iff₀ hr]; linarith
  have h2 : (ρ / r) ^ (-1 : ℤ) ≤ 1 := by
    rw [zpow_neg_one]; exact inv_le_one_of_one_le₀ h1
  have h3 : gaussNorm (tNeg t) r ≤ μ := (gaussNorm_trunc_le hr hc _).trans hμ
  have h4 : 0 ≤ gaussNorm (tNeg t) r := gaussNorm_nonneg hr
  calc gaussNorm (tNeg t) r * (ρ / r) ^ (-1 : ℤ) ≤ gaussNorm (tNeg t) r * 1 :=
        mul_le_mul_of_nonneg_left h2 h4
    _ ≤ μ := by rw [mul_one]; exact h3
end GroundTheory.PAdicHodge.Laurent
