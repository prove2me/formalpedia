-- Prove2me | solution 1 for Noba2021.Bridges.barrierDensityGlobalProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:03:47.291549+00:00
-- url     : https://prove2.me/submissions/0949a2e9-aec3-4c41-91a9-331b96666a0c

import Theorems.hex_4f.hex_53.Thm_Noba2021_Bridges_affineExteriorGlue
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (a β : ℝ) (ha : 0 ≤ a) (hβ : 1 ≤ β)
    (hg : Antitone g) (hB : ∀ x ≤ a, g x ∈ Icc 1 β)
    (hlo : ∀ x ≤ 0, f x = f 0+β*x) (hhi : ∀ x ≥ a, f x = f a+x-a)
    (hprim : ∀ x ∈ Icc 0 a, f x-f 0 = ∫ u in (0:ℝ)..x, g u) :
    ∃ d : ℝ → ℝ, Antitone d ∧ (∀ x, d x ∈ Icc 1 β) ∧
      (∀ x ≥ a, d x = 1) ∧ (∀ x ∈ Ioo 0 a, d x = g x) ∧
      (∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) := by
  let d (x : ℝ) := if x < 0 then β else if a ≤ x then 1 else g x
  have hb (x : ℝ) : d x ∈ Icc 1 β := by
    unfold d
    split_ifs with h₁ h₂
    · exact ⟨hβ,le_rfl⟩
    · exact ⟨le_rfl,hβ⟩
    · exact hB x (lt_of_not_ge h₂).le
  have hhi' (x : ℝ) (hx : a ≤ x) : d x = 1 := by
    simp only [d,if_neg (ha.trans hx).not_gt,if_pos hx]
  have hmid (x : ℝ) (hx : x ∈ Ioo 0 a) : d x = g x := by
    simp only [d,if_neg hx.1.not_gt,if_neg hx.2.not_ge]
  have hm : Antitone d := by
    intro x y hxy
    by_cases h : x < 0
    · simpa only [d,if_pos h] using (hb y).2
    · by_cases hy : a ≤ y
      · rw [hhi' y hy]
        exact (hb x).1
      · have hy' : ¬ y < 0 := fun hy' => h (hxy.trans_lt hy')
        have hx' : ¬ a ≤ x := fun hx' => hy (hx'.trans hxy)
        simp only [d,if_neg h,if_neg hy',if_neg hy,if_neg hx']
        exact hg hxy
  exact ⟨d,hm,hb,hhi',hmid,Noba2021.Bridges.affineExteriorGlue f d g a β ha hm hlo hhi
    (fun x hx => by simp only [d,if_pos hx]) (fun x hx => hhi' x hx.le) hmid hprim⟩
