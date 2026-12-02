-- Prove2me | solution 1 for DeGiorgi.HasDerivAt.deriv_eq_zero_of_zero_and_not_isolated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:57:21.748737+00:00
-- url     : https://prove2.me/submissions/23bdde06-d1e0-4dda-8782-57142e3961ac

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
import Theorems.hex_3c.hex_c7.Thm_DeGiorgi_deriv_ne_zero_implies_isolated_zero

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
namespace HasDerivAt
theorem _root_.solution {f : ℝ → ℝ} {x c : ℝ}
    (hf : HasDerivAt f c x) (hfx : f x = 0)
    (hni : ∀ δ > 0, ∃ y, y ≠ x ∧ |y - x| < δ ∧ f y = 0) :
    c = 0 := by
  by_contra hc
  obtain ⟨δ, hδ_pos, hδ⟩ := deriv_ne_zero_implies_isolated_zero hf hfx hc
  obtain ⟨y, hy_ne, hy_lt, hy_zero⟩ := hni δ hδ_pos
  exact hδ (y - x) (by rwa [abs_pos, sub_ne_zero]) hy_lt (by rwa [add_sub_cancel])
end HasDerivAt
end DeGiorgi
