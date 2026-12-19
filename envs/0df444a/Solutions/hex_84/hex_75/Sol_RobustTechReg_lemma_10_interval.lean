-- Prove2me | solution 1 for RobustTechReg.lemma_10_interval
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:37:48.85209+00:00
-- url     : https://prove2.me/submissions/49ba1010-f394-4ba7-8486-2b70f3939fce
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_44.hex_72.Thm_RobustTechReg_lemma_10_boundary_prior
import Theorems.hex_f4.hex_de.Thm_RobustTechReg_lemma_10_interval_interior

set_option autoImplicit false

open MeasureTheory

open RobustTechReg in
theorem solution (L : TechSpace) (a b : ℝ) (hab : a ≤ b) (hL : L.carrier = Set.Icc a b)
    (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hmono : Monotone (woPath (v.comp g) L μ₀))
    (hrc : ∀ l, ContinuousWithinAt (woPath (v.comp g) L μ₀) (Set.Ici l) l) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by
  by_cases h : μ₀ = 0 ∨ μ₀ = 1
  · exact lemma_10_boundary_prior L μ₀ h v hv g hg hgc
  · push_neg at h
    exact lemma_10_interval_interior L a b hab hL μ₀
      ⟨lt_of_le_of_ne hμ₀.1 (Ne.symm h.1), lt_of_le_of_ne hμ₀.2 h.2⟩ v hv g hg hgc hmono hrc
