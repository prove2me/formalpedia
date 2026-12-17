-- Prove2me | solution 1 for Sublemma.MO.mo_333567
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T02:08:11.961592+00:00
-- url     : https://prove2.me/submissions/9c0307a1-6c18-49c3-aed0-bd8222c0b2c6

import Mathlib
import Definitions.hex_e1.hex_65.Def_Sublemma_Rem_mo_333567

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Problem

namespace MO333567

/-- Every `v i` is at most `r i` from the box centre, when the balls pairwise overlap. -/
theorem boxCenter_dist_le {m d : ℕ} (v : Fin (m+1) → Fin d → ℝ) (r : Fin (m+1) → ℝ)
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i j, dist (v i) (v j) ≤ r i + r j) (i : Fin (m+1)) :
    dist (boxCenter v r) (v i) ≤ r i := by
  rw [dist_pi_le_iff (hr i)]
  intro j
  rw [Real.dist_eq, abs_le]
  have hlow : v i j - r i ≤ boxCenter v r j :=
    Finset.le_sup' (fun l => v l j - r l) (Finset.mem_univ i)
  have hhigh : boxCenter v r j ≤ v i j + r i := by
    refine Finset.sup'_le _ _ (fun l _ => ?_)
    have hd : dist (v l j) (v i j) ≤ dist (v l) (v i) := dist_le_pi_dist _ _ j
    have hlr : dist (v l) (v i) ≤ r l + r i := h l i
    have : |v l j - v i j| ≤ r l + r i := by
      rw [Real.dist_eq] at hd; linarith
    have := (abs_le.mp this).2
    linarith
  constructor <;> linarith

/-- Part 1: the pairwise condition is equivalent to the box centre working. -/
theorem part1 (m d : ℕ) (v : Fin (m+1) → Fin d → ℝ) (r : Fin (m+1) → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    ((∀ i j, dist (v i) (v j) ≤ r i + r j) ↔ (∀ i, dist (boxCenter v r) (v i) ≤ r i)) := by
  constructor
  · intro h i; exact boxCenter_dist_le v r hr h i
  · intro h i j
    have h1 : dist (v i) (boxCenter v r) ≤ r i := by rw [dist_comm]; exact h i
    have h2 : dist (boxCenter v r) (v j) ≤ r j := h j
    calc dist (v i) (v j) ≤ dist (v i) (boxCenter v r) + dist (boxCenter v r) (v j) :=
          dist_triangle _ _ _
      _ ≤ r i + r j := by linarith

/-- The three radii are nonnegative. -/
theorem radius_nonneg {d : ℕ} (a b c : Fin d → ℝ) : 0 ≤ radius a b c := by
  have : dist b c ≤ dist b a + dist a c := dist_triangle _ _ _
  rw [dist_comm b a] at this
  simp only [radius]; linarith

/-- The lower bound: every point costs at least half the perimeter. -/
theorem cost3_lower {d : ℕ} (a b c x : Fin d → ℝ) :
    (dist a b + dist a c + dist b c) / 2 ≤ cost3 a b c x := by
  have h1 : dist a b ≤ dist x a + dist x b := by
    rw [dist_comm x a]; exact dist_triangle _ _ _
  have h2 : dist a c ≤ dist x a + dist x c := by
    rw [dist_comm x a]; exact dist_triangle _ _ _
  have h3 : dist b c ≤ dist x b + dist x c := by
    rw [dist_comm x b]; exact dist_triangle _ _ _
  simp only [cost3]; linarith

/-- The three radii saturate the pairwise overlap condition. -/
theorem pair3 {d : ℕ} (a b c : Fin d → ℝ) (i j : Fin 3) :
    dist ((![a,b,c] : Fin 3 → Fin d → ℝ) i) ((![a,b,c] : Fin 3 → Fin d → ℝ) j)
      ≤ (![radius a b c, radius b c a, radius c a b] : Fin 3 → ℝ) i
        + (![radius a b c, radius b c a, radius c a b] : Fin 3 → ℝ) j := by
  have hab := dist_comm a b
  have hac := dist_comm a c
  have hbc := dist_comm b c
  have t1 : dist b c ≤ dist b a + dist a c := dist_triangle _ _ _
  have t2 : dist a c ≤ dist a b + dist b c := dist_triangle _ _ _
  have t3 : dist a b ≤ dist a c + dist c b := dist_triangle _ _ _
  fin_cases i <;> fin_cases j <;> simp [radius] <;> linarith

/-- The centre of three points achieves half the perimeter. -/
theorem cost3_center3 {d : ℕ} (a b c : Fin d → ℝ) :
    cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 := by
  have hr : ∀ i : Fin 3, 0 ≤ (![radius a b c, radius b c a, radius c a b] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i
    · exact radius_nonneg a b c
    · exact radius_nonneg b c a
    · exact radius_nonneg c a b
  have hle := fun i => boxCenter_dist_le (![a,b,c] : Fin 3 → Fin d → ℝ)
    (![radius a b c, radius b c a, radius c a b] : Fin 3 → ℝ) hr (pair3 a b c) i
  have h0 : dist (center3 a b c) a ≤ radius a b c := by
    have := hle 0; simpa [center3] using this
  have h1 : dist (center3 a b c) b ≤ radius b c a := by
    have := hle 1; simpa [center3] using this
  have h2 : dist (center3 a b c) c ≤ radius c a b := by
    have := hle 2; simpa [center3] using this
  have hab := dist_comm a b
  have hac := dist_comm a c
  have hbc := dist_comm b c
  have hlb := cost3_lower a b c (center3 a b c)
  simp only [cost3, radius] at *
  linarith

/-- `center3` minimises the cost. -/
theorem center3_min {d : ℕ} (a b c x : Fin d → ℝ) :
    cost3 a b c (center3 a b c) ≤ cost3 a b c x := by
  rw [cost3_center3]; exact cost3_lower a b c x

/-- `a` is itself optimal exactly when it lies "between" `b` and `c`. -/
theorem vertex_opt_iff {d : ℕ} (a b c : Fin d → ℝ) :
    ((∀ x, cost3 a b c a ≤ cost3 a b c x) ↔ dist b c = dist a b + dist a c) := by
  have hself : cost3 a b c a = dist a b + dist a c := by
    simp [cost3, dist_self]
  have htri : dist b c ≤ dist a b + dist a c := by
    have := dist_triangle b a c
    rw [dist_comm b a] at this; exact this
  constructor
  · intro h
    have := h (center3 a b c)
    rw [cost3_center3, hself] at this
    linarith
  · intro h x
    have hlb := cost3_lower a b c x
    rw [hself]
    linarith

/-- MathOverflow 333567. -/
theorem mo_333567 :
    (∀ m d : ℕ, ∀ v : Fin (m+1) → Fin d → ℝ, ∀ r : Fin (m+1) → ℝ,
      (∀ i, 0 ≤ r i) →
      ((∀ i j, dist (v i) (v j) ≤ r i + r j) ↔
       (∀ i, dist (boxCenter v r) (v i) ≤ r i))) ∧
    (∀ d : ℕ, ∀ a b c : Fin d → ℝ,
      cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 ∧
      (∀ x, cost3 a b c (center3 a b c) ≤ cost3 a b c x) ∧
      ((∀ x, cost3 a b c a ≤ cost3 a b c x) ↔ dist b c = dist a b + dist a c)) :=
  ⟨fun m d v r hr => part1 m d v r hr,
   fun d a b c => ⟨cost3_center3 a b c, center3_min a b c, vertex_opt_iff a b c⟩⟩

end MO333567

-- ===== the target theorem, at top level =====
open Problem in
theorem solution :
    (∀ m d : ℕ, ∀ v : Fin (m+1) → Fin d → ℝ, ∀ r : Fin (m+1) → ℝ,
      (∀ i, 0 ≤ r i) →
      ((∀ i j, dist (v i) (v j) ≤ r i + r j) ↔
       (∀ i, dist (boxCenter v r) (v i) ≤ r i))) ∧
    (∀ d : ℕ, ∀ a b c : Fin d → ℝ,
      cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 ∧
      (∀ x, cost3 a b c (center3 a b c) ≤ cost3 a b c x) ∧
      ((∀ x, cost3 a b c a ≤ cost3 a b c x) ↔ dist b c = dist a b + dist a c)) :=
  MO333567.mo_333567
