-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.summable_cf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:06:15.145205+00:00
-- url     : https://prove2.me/submissions/1a8c03a6-037f-483c-912d-4b61ca8976e5

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
import Theorems.hex_43.hex_4e.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_cf_nonneg
import Theorems.hex_32.hex_50.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_cf_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z]
variable {S : Set (Z → ℂ)} {B : ℕ → ℝ}
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution (hB : ∀ N, ∀ u ∈ S, ∀ z, (1 + ‖z‖) ^ N * ‖u z‖ ≤ B N) (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Summable fun j => cf S j * ((2 : ℝ) ^ j) ^ m * c := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (cf_nonneg hB j) (by positivity)) hc)
    (fun j => ?_) ((summable_geometric_two.mul_left (2 ^ (m + 1) * max (B (m + 1)) 0)).mul_right c)
  apply mul_le_mul_of_nonneg_right _ hc
  have h := cf_mul_le hB (m + 1) j
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  rw [pow_succ, ← mul_assoc] at h
  rw [one_div_pow, ← div_eq_mul_one_div, le_div_iff₀ hp]
  exact h
end PositivityTheory.Rg.Rsw.L.LWMaj
