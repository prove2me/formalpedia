-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.mem_env_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:52.221176+00:00
-- url     : https://prove2.me/submissions/c4b3db1c-4b27-446b-a02f-7632ccc4a27c

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA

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
theorem _root_.solution (hB : ∀ N, ∀ u ∈ S, ∀ z, (1 + ‖z‖) ^ N * ‖u z‖ ≤ B N) (N j : ℕ) :
    ∀ r ∈ env S j, r * ((2 : ℝ) ^ j) ^ N ≤ 2 ^ N * max (B N) 0 := by
  intro r hr
  rcases hr with rfl | ⟨u, hu, z, hz, rfl⟩
  · rw [zero_mul]; positivity
  · have h1 : ((2 : ℝ) ^ j) ^ N ≤ 2 ^ N * (1 + ‖z‖) ^ N := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rcases hz with rfl | hz
      · rw [pow_zero]; nlinarith [norm_nonneg z]
      · nlinarith [norm_nonneg z]
    calc ‖u z‖ * ((2 : ℝ) ^ j) ^ N ≤ ‖u z‖ * (2 ^ N * (1 + ‖z‖) ^ N) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = 2 ^ N * ((1 + ‖z‖) ^ N * ‖u z‖) := by ring
      _ ≤ 2 ^ N * max (B N) 0 :=
          mul_le_mul_of_nonneg_left ((hB N u hu z).trans (le_max_left _ _)) (by positivity)
end PositivityTheory.Rg.Rsw.L.LWMaj
