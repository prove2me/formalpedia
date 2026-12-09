-- Prove2me | solution 1 for Noba2021.Bridges.barrierDensityShapeFromInterior
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:49:55.376308+00:00
-- url     : https://prove2.me/submissions/949a379b-ca04-4315-bd46-5af1c1c6d1da

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_4f.hex_53.Thm_Noba2021_Bridges_affineExteriorGlue
import Theorems.hex_49.hex_89.Thm_Noba2021_Bridges_boundedAntitonePrimitiveShape
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (a β : ℝ) (ha : 0 ≤ a) (hβ : 1 ≤ β)
    (hg : AntitoneOn g (Ioo 0 a))
    (hB : ∀ x ∈ Ioo 0 a, 1 ≤ g x ∧ g x ≤ β)
    (hlo : ∀ x ≤ 0, f x = f 0+β*x)
    (hhi : ∀ x ≥ a, f x = f a+x-a)
    (hfint : ∀ x ∈ Icc 0 a, f x-f 0 = ∫ u in (0:ℝ)..x, g u) :
    Slopes f β ∧ ConcaveOn ℝ (Ioi 0) f := by
  let d (x : ℝ) := if x ≤ 0 then β else if a ≤ x then 1 else g x
  have hB' (x : ℝ) : 1 ≤ d x ∧ d x ≤ β := by
    unfold d
    split_ifs with h₁ h₂
    · exact ⟨hβ,le_rfl⟩
    · exact ⟨le_rfl,hβ⟩
    · exact hB x ⟨lt_of_not_ge h₁,lt_of_not_ge h₂⟩
  have hD : Antitone d := by
    intro x y hxy
    by_cases h₁ : x ≤ 0
    · simpa only [d,if_pos h₁] using (hB' y).2
    · by_cases h₂ : a ≤ y
      · have hy : ¬ y ≤ 0 := fun hy => h₁ (hxy.trans hy)
        simpa only [d,if_neg hy,if_pos h₂] using (hB' x).1
      · have hy : ¬ y ≤ 0 := fun hy => h₁ (hxy.trans hy)
        have h₃ : ¬ a ≤ x := fun hx => h₂ (hx.trans hxy)
        simp only [d,if_neg h₁,if_neg hy,if_neg h₂,if_neg h₃]
        exact hg ⟨lt_of_not_ge h₁,lt_of_not_ge h₃⟩ ⟨lt_of_not_ge hy,lt_of_not_ge h₂⟩ hxy
  have hA := Noba2021.Bridges.affineExteriorGlue f d g a β ha hD hlo hhi
    (fun x hx => by simp only [d,if_pos hx.le])
    (fun x hx => by simp only [d,if_neg (ha.trans_lt hx).not_ge,if_pos hx.le])
    (fun x hx => by simp only [d,if_neg hx.1.not_ge,if_neg hx.2.not_ge]) hfint
  exact Noba2021.Bridges.boundedAntitonePrimitiveShape f d β hD hB' hA
