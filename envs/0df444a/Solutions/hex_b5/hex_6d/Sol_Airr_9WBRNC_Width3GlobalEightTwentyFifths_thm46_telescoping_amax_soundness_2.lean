-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm46_telescoping_amax_soundness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:20:10.543854+00:00
-- url     : https://prove2.me/submissions/e4ed85e3-cc11-4539-ae00-d4efdd6a0782

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC
import Theorems.hex_af.hex_82.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_telescoping_amax_aux

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution
    (F1 : Int → Int) (F2 : Int → Prop) (A_min A_max S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int) (hg : ∀ k, g k ≤ g (k + 1)) (K : Nat)
    (htop : A_max < g K ∨ 0 < F1 (g K))
    (hba : A_min ≤ g 0 → F2 (S - g 0))
    (hbb : A_min ≤ g K → F2 (S - A_min))
    (hstep : ∀ k, k < K → A_min ≤ g (k + 1) → g k ≤ A_max → F1 (g k) ≤ 0 → F2 (S - g (k + 1)))
    (A : Int) (hmin : A_min ≤ A) (hmax : A ≤ A_max) :
    0 < F1 A ∨ F2 (S - A) := by
  if hF1 : 0 < F1 A then
    exact Or.inl hF1
  else
    have hF1le : F1 A ≤ 0 := by omega
    if hle : A ≤ g K then
      exact Or.inr (telescoping_amax_aux F1 F2 A_min A_max S hmono hconc g hg K A hmin hmax hle hF1le hba hbb hstep)
    else
      have hgt : g K < A := by omega
      cases htop with
      | inl hemp => omega
      | inr hf1 =>
        have h := hmono (g K) A (Int.le_of_lt hgt)
        omega
