-- Prove2me | solution 1 for SymQStab.Nine.intervalInterpolationHigh
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:26:36.971245+00:00
-- url     : https://prove2.me/submissions/266d66fc-b611-47ef-87b9-da427080a8cb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Theorems.hex_13.hex_d9.Thm_SymQStab_Nine_intervalInterpolationMid
import Theorems.hex_0c.hex_f2.Thm_SymQStab_Nine_intervalInterpolationTop

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp Sq)

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      (expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ) →
      ∀ q : ℝ, 2 ≤ q → q ≤ 9 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  intro N f ρ hbal hbool hndict hpos hlt1 h9 q hq2 hq9
  rcases le_or_gt q 3 with hmid | htop
  · exact SymQStab.Nine.intervalInterpolationMid N f ρ hbal hbool hndict hpos hlt1 q hq2 hmid
  · exact SymQStab.Nine.intervalInterpolationTop N f ρ hbal hbool hndict hpos hlt1 h9 q (le_of_lt htop) hq9
