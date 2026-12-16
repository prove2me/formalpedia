-- Prove2me | solution 1 for XORFullTiltAux.classical_xor_relaxation
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T17:26:12.515406+00:00
-- url     : https://prove2.me/submissions/6d6df659-f798-4f09-a46e-24d13309eace

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame

set_option autoImplicit false
open Matrix Kronecker
open XORFullTilt.Hardness

/-- Direct proof of the classical conjunct of Lemma 3.3. -/
theorem solution {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (G : TiltedGame X Y) :
    classicalValue (xorRelaxation G).game = classicalValue G.game := by
  classical
  unfold classicalValue
  congr 1
  ext v
  constructor
  · rintro ⟨g, h, rfl⟩
    by_cases hb : g G.bottom = false
    · have hD : ∀ xy : X × Y, G.game.D xy.1 xy.2 (g xy.1) (h xy.2) =
          (xorRelaxation G).game.D xy.1 xy.2 (g xy.1) (h xy.2) := by
        rintro ⟨x, y⟩
        rw [G.rule, (xorRelaxation G).rule]
        by_cases hxb : x = G.bottom
        · subst x
          simp [xorRelaxation, hb]
        · by_cases hp : Bool.xor (g x) (h y) = G.f x y <;>
            simp [xorRelaxation, hxb, hp]
      refine ⟨g, h, ?_⟩
      unfold deterministicValue
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [← hD (x, y)]; simp [xorRelaxation]
    · have hbt : g G.bottom = true := by
        cases hg : g G.bottom <;> simp_all
      let g0 : X → Bool := fun x => ! g x
      let h0 : Y → Bool := fun y => ! h y
      have hD : ∀ xy : X × Y, G.game.D xy.1 xy.2 (g0 xy.1) (h0 xy.2) =
          (xorRelaxation G).game.D xy.1 xy.2 (g xy.1) (h xy.2) := by
        rintro ⟨x, y⟩
        rw [G.rule, (xorRelaxation G).rule]
        by_cases hxb : x = G.bottom
        · subst x
          simp [xorRelaxation, h0, hbt]
        · have hflip : Bool.xor (g0 x) (h0 y) = Bool.xor (g x) (h y) := by
            dsimp [g0, h0]
            cases g x <;> cases h y <;> rfl
          by_cases hp : Bool.xor (g x) (h y) = G.f x y <;>
            simp [xorRelaxation, hxb, hflip, hp]
      refine ⟨g0, h0, ?_⟩
      unfold deterministicValue
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [← hD (x, y)]; simp [xorRelaxation]
  · rintro ⟨g, h, rfl⟩
    let g0 : X → Bool := fun x => if x = G.bottom then false else g x
    have hD : ∀ xy : X × Y, G.game.D xy.1 xy.2 (g xy.1) (h xy.2) =
        (xorRelaxation G).game.D xy.1 xy.2 (g0 xy.1) (h xy.2) := by
      rintro ⟨x, y⟩
      rw [G.rule, (xorRelaxation G).rule]
      by_cases hxb : x = G.bottom
      · subst x
        simp [xorRelaxation, g0]
      · by_cases hp : Bool.xor (g x) (h y) = G.f x y <;>
          simp [xorRelaxation, g0, hxb, hp]
    refine ⟨g0, h, ?_⟩
    unfold deterministicValue
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [← hD (x, y)]; simp [xorRelaxation]
