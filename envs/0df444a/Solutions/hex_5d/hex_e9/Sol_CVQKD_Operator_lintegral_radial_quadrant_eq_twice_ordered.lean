-- Prove2me | solution 1 for CVQKD.Operator.lintegral_radial_quadrant_eq_twice_ordered
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:43.088465+00:00
-- url     : https://prove2.me/submissions/d889df9b-2486-43e2-b347-8ac5a7cebb5e

import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass

noncomputable section

/-! Focused real eigenvalue coordinates for the complex two-column Gram integral.
The input u is the squared norm of the nonzero first column. The ordered
eigenvalues x>u>y>0 map to the two positive squared column coordinates. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
open CVQKD
open CVQKD.Operator

theorem solution
    (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) :
    (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0,
      ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2)) =
      2 * ∫⁻ p in radialOrderedChamber,
        ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2) := by
  let G := fun p : ℝ × ℝ =>
    ENNReal.ofReal ((p.1-p.2)^2) * H (p.1+p.2) (p.1*p.2)
  have hG : Measurable G :=
    ((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal.mul
      (hH.comp ((measurable_fst.add measurable_snd).prodMk
        (measurable_fst.mul measurable_snd)))
  let F := radialOrderedChamber.indicator G
  have hF : Measurable F := hG.indicator measurableSet_radialOrderedChamber
  have hswap (p : ℝ × ℝ) : G p.swap = G p := by
    dsimp [G]
    rw [add_comm p.2, mul_comm p.2, sub_sq_comm]
  have hsplit : (Ioi (0:ℝ) ×ˢ Ioi 0).indicator G =
      fun p => F p + F p.swap := by
    funext p
    by_cases hp : p ∈ Ioi (0:ℝ) ×ˢ Ioi 0
    · rw [indicator_of_mem hp]
      rcases lt_trichotomy p.2 p.1 with h | h | h
      · rw [show F p = G p from indicator_of_mem
          (show p ∈ radialOrderedChamber from ⟨hp.2,h⟩) _]
        have hnot : p.swap ∉ radialOrderedChamber := by
          intro he; exact (lt_asymm h he.2)
        rw [show F p.swap = 0 from indicator_of_notMem hnot _, add_zero]
      · have he : G p = 0 := by simp [G, h]
        have hnot : p ∉ radialOrderedChamber := by intro he; exact (ne_of_lt he.2) h
        have hnot' : p.swap ∉ radialOrderedChamber := by
          intro he; exact (ne_of_lt he.2) h.symm
        rw [he, show F p = 0 from indicator_of_notMem hnot _,
          show F p.swap = 0 from indicator_of_notMem hnot' _, add_zero]
      · have hnot : p ∉ radialOrderedChamber := by intro he; exact (lt_asymm h he.2)
        rw [show F p = 0 from indicator_of_notMem hnot _,
          show F p.swap = G p.swap from indicator_of_mem
            (show p.swap ∈ radialOrderedChamber from ⟨hp.1,h⟩) _, zero_add, hswap]
    · have hnot : p ∉ radialOrderedChamber := by
        intro he; exact hp ⟨he.1.trans he.2,he.1⟩
      have hnot' : p.swap ∉ radialOrderedChamber := by
        intro he; exact hp ⟨he.1,he.1.trans he.2⟩
      rw [indicator_of_notMem hp, show F p = 0 from indicator_of_notMem hnot _,
        show F p.swap = 0 from indicator_of_notMem hnot' _, add_zero]
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioi 0, G p) = 2 * ∫⁻ p in radialOrderedChamber, G p
  rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi), hsplit,
    lintegral_add_left hF]
  have he : (∫⁻ p : ℝ × ℝ, F p.swap) = ∫⁻ p, F p := by
    exact lintegral_prod_swap F
  rw [he, ← two_mul, lintegral_indicator measurableSet_radialOrderedChamber]
