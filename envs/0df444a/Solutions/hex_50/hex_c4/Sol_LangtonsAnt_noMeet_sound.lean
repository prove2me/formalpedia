-- Prove2me | solution 1 for LangtonsAnt.noMeet_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:27.570061+00:00
-- url     : https://prove2.me/submissions/a4a92b5e-51a7-4634-907c-ad759519ec7b

import Definitions.hex_6e.hex_e5.Def_LangtonsAnt_NoMeet

/-
Two cells of a box that never coincide.

A cell of a box is `c + Σ ν j · v j` (`bcellAt`). `noMeet c₁ c₂` is a test that, if it returns
`true`, implies that the two cells differ for all values of the parameters (`noMeet_sound`). The
test looks at the two diagonal coordinates `x + y` and `x - y` separately. In each of them the
question is whether a number `γ` is a sum `Σ ν j · g j` with natural `ν j`, and the test says no in
three cases: all `g j ≥ 0` and `γ < 0`; all `g j ≤ 0` and `γ > 0`; the greatest common divisor of
the `g j` does not divide `γ`. The test is not complete, and it need not be: it is used to make
sure that the ant of a family does not stand on a cell before a certain time, and if it fails,
the function that uses it gives up.
-/

namespace LangtonsAnt

/-! ### Sums with natural coefficients -/

theorem sumN_neg (ν : Nat → Nat) : ∀ (bs : List Int) (i : Nat),
    sumN ν i (bs.map (fun b => -b)) = - sumN ν i bs
  | [], _ => by
    show (0 : Int) = -0
    omega
  | b :: bs, i => by
    show (ν i : Int) * (-b) + sumN ν (i + 1) (bs.map (fun b => -b)) = -((ν i : Int) * b + sumN ν (i + 1) bs)
    rw [sumN_neg ν bs (i + 1), Int.mul_neg]
    omega

theorem sumN_diffL (ν : Nat → Nat) : ∀ (as bs : List Int) (i : Nat),
    sumN ν i (diffL as bs) = sumN ν i as - sumN ν i bs
  | [], bs, i => by
    show sumN ν i (bs.map (fun b => -b)) = 0 - sumN ν i bs
    rw [sumN_neg]
    omega
  | a :: as, [], i => by
    show (ν i : Int) * a + sumN ν (i + 1) (diffL as []) = (ν i : Int) * a + sumN ν (i + 1) as - 0
    rw [sumN_diffL ν as [] (i + 1)]
    show (ν i : Int) * a + (sumN ν (i + 1) as - 0) = (ν i : Int) * a + sumN ν (i + 1) as - 0
    omega
  | a :: as, b :: bs, i => by
    show (ν i : Int) * (a - b) + sumN ν (i + 1) (diffL as bs)
      = (ν i : Int) * a + sumN ν (i + 1) as - ((ν i : Int) * b + sumN ν (i + 1) bs)
    rw [sumN_diffL ν as bs (i + 1), Int.mul_sub]
    omega

theorem lin_x_add_y (ν : Nat → Nat) : ∀ (vs : List Cell) (i : Nat),
    (lin ν i vs).x + (lin ν i vs).y = sumN ν i (vs.map (fun v => v.x + v.y))
  | [], _ => by
    show (0 : Int) + 0 = 0
    omega
  | v :: vs, i => by
    show ((ν i : Int) * v.x + (lin ν (i + 1) vs).x) + ((ν i : Int) * v.y + (lin ν (i + 1) vs).y)
      = (ν i : Int) * (v.x + v.y) + sumN ν (i + 1) (vs.map (fun v => v.x + v.y))
    rw [← lin_x_add_y ν vs (i + 1), Int.mul_add]
    omega

theorem lin_x_sub_y (ν : Nat → Nat) : ∀ (vs : List Cell) (i : Nat),
    (lin ν i vs).x - (lin ν i vs).y = sumN ν i (vs.map (fun v => v.x - v.y))
  | [], _ => by
    show (0 : Int) - 0 = 0
    omega
  | v :: vs, i => by
    show ((ν i : Int) * v.x + (lin ν (i + 1) vs).x) - ((ν i : Int) * v.y + (lin ν (i + 1) vs).y)
      = (ν i : Int) * (v.x - v.y) + sumN ν (i + 1) (vs.map (fun v => v.x - v.y))
    rw [← lin_x_sub_y ν vs (i + 1), Int.mul_sub]
    omega

/-! ### Three reasons for which a number is no such sum -/

theorem sumN_nonneg (ν : Nat → Nat) : ∀ (gs : List Int) (i : Nat),
    gs.all (fun g => decide (0 ≤ g)) = true → 0 ≤ sumN ν i gs
  | [], _, _ => Int.le_refl 0
  | g :: gs, i, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 : 0 ≤ (ν i : Int) * g := Int.mul_nonneg (Int.natCast_nonneg _) (of_decide_eq_true h.1)
    have h2 := sumN_nonneg ν gs (i + 1) h.2
    show 0 ≤ (ν i : Int) * g + sumN ν (i + 1) gs
    omega

theorem sumN_nonpos (ν : Nat → Nat) : ∀ (gs : List Int) (i : Nat),
    gs.all (fun g => decide (g ≤ 0)) = true → sumN ν i gs ≤ 0
  | [], _, _ => Int.le_refl 0
  | g :: gs, i, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have hg : g ≤ 0 := of_decide_eq_true h.1
    have h1 : 0 ≤ (ν i : Int) * (-g) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    rw [Int.mul_neg] at h1
    have h2 := sumN_nonpos ν gs (i + 1) h.2
    show (ν i : Int) * g + sumN ν (i + 1) gs ≤ 0
    omega

theorem gcdL_dvd : ∀ (gs : List Int) (g : Int), g ∈ gs → (gcdL gs : Int) ∣ g
  | [], _, h => by cases h
  | a :: gs, g, h => by
    rcases List.mem_cons.mp h with e | h'
    · rw [e]
      have h1 : ((Nat.gcd a.natAbs (gcdL gs) : Nat) : Int) ∣ (a.natAbs : Int) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      exact Int.dvd_trans h1 (Int.natAbs_dvd.mpr (Int.dvd_refl a))
    · have h1 : ((Nat.gcd a.natAbs (gcdL gs) : Nat) : Int) ∣ (gcdL gs : Int) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      exact Int.dvd_trans h1 (gcdL_dvd gs g h')

theorem sumN_dvd (ν : Nat → Nat) (d : Int) : ∀ (gs : List Int) (i : Nat),
    (∀ g, g ∈ gs → d ∣ g) → d ∣ sumN ν i gs
  | [], _, _ => Int.dvd_zero d
  | g :: gs, i, h => by
    show d ∣ (ν i : Int) * g + sumN ν (i + 1) gs
    exact Int.dvd_add (Int.dvd_trans (h g List.mem_cons_self) (Int.dvd_mul_left _ _))
      (sumN_dvd ν d gs (i + 1) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')))

theorem noSol_sound {gs : List Int} {γ : Int} (h : noSol gs γ = true) (ν : Nat → Nat) (i : Nat) :
    sumN ν i gs ≠ γ := by
  intro e
  unfold noSol at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rw [Bool.and_eq_true] at h
    have h1 := sumN_nonneg ν gs i h.1
    have h2 : γ < 0 := of_decide_eq_true h.2
    omega
  · rw [Bool.and_eq_true] at h
    have h1 := sumN_nonpos ν gs i h.1
    have h2 : 0 < γ := of_decide_eq_true h.2
    omega
  · have hd : (gcdL gs : Int) ∣ γ := by
      rw [← e]
      exact sumN_dvd ν _ gs i (gcdL_dvd gs)
    by_cases h0 : gcdL gs = 0
    · rw [if_pos h0] at h
      have hne : γ ≠ 0 := of_decide_eq_true h
      rw [h0] at hd
      exact hne (Int.zero_dvd.mp hd)
    · rw [if_neg h0] at h
      have hne : γ % (gcdL gs : Int) ≠ 0 := of_decide_eq_true h
      exact hne (Int.emod_eq_zero_of_dvd hd)

/-! ### Two cells of a box -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {c₁ c₂ : BCell} (h : noMeet c₁ c₂ = true) (ν : Nat → Nat) :
    bcellAt ν c₁ ≠ bcellAt ν c₂ := by
  intro e
  have ex : c₁.1.x + (lin ν 0 c₁.2).x = c₂.1.x + (lin ν 0 c₂.2).x := congrArg Cell.x e
  have ey : c₁.1.y + (lin ν 0 c₁.2).y = c₂.1.y + (lin ν 0 c₂.2).y := congrArg Cell.y e
  unfold noMeet at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · apply noSol_sound h ν 0
    rw [sumN_diffL, ← lin_x_add_y, ← lin_x_add_y]
    omega
  · apply noSol_sound h ν 0
    rw [sumN_diffL, ← lin_x_sub_y, ← lin_x_sub_y]
    omega
