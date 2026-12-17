-- Prove2me | solution 2 for Sublemma.MO.mo_333567
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:45:50.961358+00:00
-- url     : https://prove2.me/submissions/d26ab910-00c7-4fbe-a58a-bb5d16b2daf9

import Mathlib
import Definitions.hex_e1.hex_65.Def_Sublemma_Rem_mo_333567

set_option autoImplicit false

open Problem

-- Same argument as the merged proof: in the sup metric balls are boxes, so the coordinatewise max of
-- the lower box ends lies in every box (part 1); the radii (ab + ac - bc)/2, ... make the center
-- cost (ab + ac + bc)/2, a lower bound for every point by the triangle inequality (part 2).
open Problem in
theorem solution :
    (∀ m d : ℕ, ∀ v : Fin (m+1) → Fin d → ℝ, ∀ r : Fin (m+1) → ℝ,
      (∀ i, 0 ≤ r i) →
      ((∀ i j, dist (v i) (v j) ≤ r i + r j) ↔
       (∀ i, dist (boxCenter v r) (v i) ≤ r i))) ∧
    (∀ d : ℕ, ∀ a b c : Fin d → ℝ,
      cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 ∧
      (∀ x, cost3 a b c (center3 a b c) ≤ cost3 a b c x) ∧
      ((∀ x, cost3 a b c a ≤ cost3 a b c x) ↔ dist b c = dist a b + dist a c)) := by
  have p1 {m d} (v : Fin (m + 1) → Fin d → ℝ) r (hr : ∀ i, 0 ≤ r i) :
      (∀ i j, dist (v i) (v j) ≤ r i + r j) ↔ ∀ i, dist (boxCenter v r) (v i) ≤ r i :=
    ⟨fun h k => (dist_pi_le_iff (hr k)).2 fun j => by
      rw [boxCenter, Real.dist_eq, abs_le]
      exact ⟨by linarith [Finset.le_sup' (fun i => v i j - r i) (Finset.mem_univ k)],
        sub_le_iff_le_add.2 <| Finset.sup'_le _ _ fun i _ => by
          linarith [h i k, dist_le_pi_dist (v i) (v k) j, le_abs_self (v i j - v k j),
            Real.dist_eq (v i j) (v k j)]⟩,
     fun h i j => (dist_triangle_left _ _ _).trans (add_le_add (h i) (h j))⟩
  refine ⟨fun _ _ => p1, fun d a b c => ?_⟩
  have := dist_triangle a b c; have := dist_triangle b a c; have := dist_triangle a c b
  have := dist_comm a b; have := dist_comm a c; have := dist_comm b c
  have lo x : (dist a b + dist a c + dist b c) / 2 ≤ cost3 a b c x := by
    unfold cost3
    linarith [dist_triangle a x b, dist_triangle a x c, dist_triangle b x c, dist_comm a x,
      dist_comm b x]
  have h := (p1 ![a, b, c] ![radius a b c, radius b c a, radius c a b]
    fun i => by fin_cases i <;> simp [radius] <;> linarith).1
    fun i j => by fin_cases i <;> fin_cases j <;> simp [radius] <;> linarith
  have e : cost3 a b c (center3 a b c) = _ := le_antisymm (by
    have h0 : dist (center3 a b c) a ≤ radius a b c := h 0
    have h1 : dist (center3 a b c) b ≤ radius b c a := h 1
    have h2 : dist (center3 a b c) c ≤ radius c a b := h 2
    unfold cost3; unfold radius at h0 h1 h2; linarith) (lo _)
  have : cost3 a b c a = dist a b + dist a c := by simp [cost3]
  exact ⟨e, fun x => e ▸ lo x, fun h => by linarith [h (center3 a b c)], fun h x => by linarith [lo x]⟩
