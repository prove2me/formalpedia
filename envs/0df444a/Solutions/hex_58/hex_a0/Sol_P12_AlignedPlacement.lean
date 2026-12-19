-- Prove2me | solution 1 for P12_AlignedPlacement
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:25:39.2464+00:00
-- url     : https://prove2.me/submissions/d17e5ac8-d5ab-4fe5-8e28-e323c77f8cc1

import Definitions.hex_b7.hex_c6.Def_P12_AlignedPlacementModel

namespace P12Aligned

theorem align_le_of_candidate (w e j : Nat) (hw : 0 < w) (hj : e ≤ j * w) :
    align w e ≤ j * w := by
  unfold align
  apply Nat.mul_le_mul_right
  have hh : e + w - 1 < (j + 1) * w := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hd := (Nat.div_lt_iff_lt_mul hw).2 hh
  omega

theorem greedyLower {ws e f} (p : Placement ws e f) :
    ∀ e' ≤ e, greedy ws e' ≤ f := by
  induction p with
  | nil e => intro e' h; exact h
  | @cons w ws e j f hw hj tail ih =>
    intro e' he
    simp only [greedy]
    have ha := align_le_of_candidate w e' j hw (Nat.le_trans he hj)
    exact ih _ (Nat.add_le_add_right ha w)

theorem le_align (w e : Nat) (hw : 0 < w) : e ≤ align w e := by
  unfold align
  have ha := Nat.mod_add_div (e + w - 1) w
  have hb := Nat.mod_lt (e + w - 1) hw
  rw [Nat.mul_comm w ((e + w - 1) / w)] at ha
  omega

theorem greedyAttains (ws : List Nat) (pos : ∀ w ∈ ws, 0 < w) :
    ∀ e, Placement ws e (greedy ws e) := by
  induction ws with
  | nil => intro e; exact Placement.nil e
  | cons w ws ih =>
    intro e
    have hw := pos w (by simp)
    have hp (v : Nat) (hv : v ∈ ws) : 0 < v := pos v (by simp [hv])
    exact Placement.cons hw (le_align w e hw) (ih hp (align w e + w))

theorem greedyOptimal (ws : List Nat) (pos : ∀ w ∈ ws, 0 < w) (e : Nat) :
    Placement ws e (greedy ws e) ∧ ∀ f, Placement ws e f → greedy ws e ≤ f :=
  ⟨greedyAttains ws pos e, fun _ p => greedyLower p e (Nat.le_refl e)⟩

theorem fourThenFive : greedy [2, 1, 1] 0 = 4 ∧ greedy [1, 2, 1] 0 = 5 := by decide

end P12Aligned

theorem solution : P12Aligned.Statement :=
  ⟨fun p => P12Aligned.greedyLower p, P12Aligned.greedyOptimal, P12Aligned.fourThenFive⟩
