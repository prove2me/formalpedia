-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm46_telescoping_amax_soundness
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:04:46.882094+00:00
-- url     : https://prove2.me/submissions/695bfb47-b517-413e-a586-3f378841056e

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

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
  have aux : ∀ (K' : Nat) (A' : Int),
      A_min ≤ A' → A' ≤ A_max → A' ≤ g K' → F1 A' ≤ 0 →
      (A_min ≤ g 0 → F2 (S - g 0)) →
      (A_min ≤ g K' → F2 (S - A_min)) →
      (∀ k, k < K' → A_min ≤ g (k + 1) → g k ≤ A_max → F1 (g k) ≤ 0 → F2 (S - g (k + 1))) →
      F2 (S - A') := by
    intro K'
    induction K' with
    | zero =>
      intro A' h1 h2 h3 h4 hb0 hbK hs
      exact hconc (S - g 0) (S - A_min) (S - A') (by omega) (by omega) (hb0 (by omega)) (hbK (by omega))
    | succ K' ih =>
      intro A' h1 h2 h3 h4 hb0 hbK hs
      have hgK := hg K'
      by_cases hA : A' ≤ g K'
      · exact ih A' h1 h2 hA h4 hb0 (fun _ => hbK (by omega)) (fun k hk => hs k (by omega))
      · have hF : F1 (g K') ≤ 0 := Int.le_trans (hmono _ _ (by omega)) h4
        exact hconc (S - g (K'+1)) (S - A_min) (S - A') (by omega) (by omega) (hs K' (by omega) (by omega) (by omega) hF) (hbK (by omega))
  by_cases hF : F1 A ≤ 0
  · right
    have hAK : A ≤ g K := by
      rcases htop with h | h
      · omega
      · apply Classical.byContradiction
        intro hc
        have := hmono (g K) A (by omega)
        omega
    exact aux K A hmin hmax hAK hF hba hbb hstep
  · left; omega
