-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P17.two_row_branching
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:58:57.461826+00:00
-- url     : https://prove2.me/submissions/86027f34-1fdd-49d7-8ff3-3e39cdd03fb4

import Definitions.hex_4d.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P17
import Mathlib.Tactic

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P17

open Filter MeasureTheory

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

theorem ic_pascal (k : ℕ) (z : ℤ) : integerChoose (k+1) z = integerChoose k z + integerChoose k (z-1) := by
  unfold integerChoose
  rcases lt_trichotomy z 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · subst h; simp
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, z.toNat = n + 1 := ⟨z.toNat - 1, by omega⟩
    have e : (z-1).toNat = n := by omega
    rw [hn, e, Nat.choose_succ_succ']; push_cast; ring

theorem la_snoc_le (k : ℕ) (w : Fin k → Bool) (b : Bool) (q : ℕ) (hq : q ≤ k) :
    lowerAdded (Fin.snoc w b : Fin (k+1) → Bool) q = lowerAdded w q := by
  unfold lowerAdded
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, Fin.snoc_last]
  rw [if_neg (by omega), add_zero]

theorem la_snoc_last (k : ℕ) (w : Fin k → Bool) (b : Bool) :
    lowerAdded (Fin.snoc w b : Fin (k+1) → Bool) (k+1) = lowerAdded w k + (if b then 1 else 0) := by
  unfold lowerAdded
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, Fin.snoc_last]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := i.isLt
    simp [this, Nat.lt_succ_of_lt this]
  · simp

def Good (m k r t : ℕ) (w : Fin k → Bool) : Prop :=
  r + lowerAdded w k = t ∧ ∀ q ∈ Finset.range (k + 1), 2 * (r + lowerAdded w q) ≤ m + q

theorem bp_eq (m k r t : ℕ) : branchingPaths m k r t = ∑ w : Fin k → Bool, (if Good m k r t w then 1 else 0) := by
  unfold branchingPaths Good
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1

theorem good_snoc (m k r t : ℕ) (w : Fin k → Bool) (b : Bool) :
    Good m (k+1) r t (Fin.snoc w b) ↔ 2*t ≤ m+k+1 ∧ r + lowerAdded w k + (if b then 1 else 0) = t ∧
      ∀ q ∈ Finset.range (k + 1), 2 * (r + lowerAdded w q) ≤ m + q := by
  unfold Good
  rw [la_snoc_last]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 (k+1) (Finset.mem_range.mpr (by omega))
    rw [la_snoc_last] at h3
    refine ⟨by omega, by omega, fun q hq => ?_⟩
    have hq' := Finset.mem_range.mp hq
    have := h2 q (Finset.mem_range.mpr (by omega))
    rwa [la_snoc_le k w b q (by omega)] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, fun q hq => ?_⟩
    have hq' := Finset.mem_range.mp hq
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hq') with h | h
    · subst h; rw [la_snoc_last]; omega
    · rw [la_snoc_le k w b q (by omega)]; exact h3 q (Finset.mem_range.mpr h)

theorem sum_snoc (k : ℕ) (F : (Fin (k+1) → Bool) → ℕ) :
    ∑ w, F w = ∑ w : Fin k → Bool, F (Fin.snoc w false) + ∑ w : Fin k → Bool, F (Fin.snoc w true) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

theorem main (m r : ℕ) (hr : 2*r ≤ m) : ∀ k t : ℕ, 2*t ≤ m+k+1 →
    (branchingPaths m k r t : ℝ) = integerChoose k ((t:ℤ) - r) - integerChoose k ((m:ℤ)+k-r-t+1) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have e : branchingPaths m 0 r t = if r = t then 1 else 0 := by
      rw [bp_eq, Fintype.sum_unique]
      have : Good m 0 r t default ↔ r = t := by
        have e0 : lowerAdded (default : Fin 0 → Bool) 0 = 0 := by simp [lowerAdded]
        unfold Good
        constructor
        · rintro ⟨h1, _⟩; omega
        · intro h
          refine ⟨by omega, fun q hq => ?_⟩
          have : q = 0 := by simpa using hq
          subst this; rw [e0]; omega
      split_ifs with g h h
      · rfl
      · exact absurd (this.mp g) h
      · exact absurd (this.mpr h) g
      · rfl
    rw [e]
    have z : integerChoose 0 ((m:ℤ)+(0:ℕ)-r-t+1) = 0 := by
      unfold integerChoose
      split_ifs with h
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rfl
    rw [z, sub_zero]
    unfold integerChoose
    by_cases h : r = t
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h2
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
      · simp
  | succ k ih =>
    intro t ht
    by_cases h : 2*t ≤ m+k+1
    swap
    · have hz : branchingPaths m (k+1) r t = 0 := by
        rw [bp_eq]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg]
        rintro ⟨h1, h2⟩
        have := h2 (k+1) (Finset.mem_range.mpr (by omega))
        omega
      have e : ((m:ℤ)+(k+1:ℕ)-r-t+1) = (t:ℤ) - r := by push_cast; omega
      rw [hz, e]; simp
    have rec1 : branchingPaths m (k+1) r t = branchingPaths m k r t +
        ∑ w : Fin k → Bool, (if Good m (k+1) r t (Fin.snoc w true) then 1 else 0) := by
      rw [bp_eq, sum_snoc, bp_eq m k r t]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      have : Good m (k+1) r t (Fin.snoc w false) ↔ Good m k r t w := by
        rw [good_snoc]; unfold Good; simp; intro _ _; omega
      simp only [this]
    have erhs : integerChoose (k+1) ((t:ℤ) - r) - integerChoose (k+1) ((m:ℤ)+(k+1:ℕ)-r-t+1)
        = (integerChoose k ((t:ℤ) - r) - integerChoose k ((m:ℤ)+k-r-t+1))
          + (integerChoose k ((t:ℤ) - r - 1) - integerChoose k ((m:ℤ)+k-r-t+2)) := by
      rw [ic_pascal, ic_pascal]
      have a : ((m:ℤ)+(k+1:ℕ)-r-t+1) = (m:ℤ)+k-r-t+2 := by push_cast; ring
      have b : (m:ℤ)+k-r-t+2 - 1 = (m:ℤ)+k-r-t+1 := by ring
      rw [a, b]; ring
    rw [rec1, erhs, Nat.cast_add, ih t h]
    congr 1
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have hz : (∑ w : Fin k → Bool, (if Good m (k+1) r 0 (Fin.snoc w true) then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg]; rw [good_snoc]; simp
      rw [hz]
      have a : integerChoose k (((0:ℕ):ℤ) - r - 1) = 0 := by
        unfold integerChoose; rw [if_neg (by omega)]
      have b : integerChoose k ((m:ℤ)+k-r-((0:ℕ):ℤ)+2) = 0 := by
        unfold integerChoose
        rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [a, b]; simp
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t-1, by omega⟩
      have hz : (∑ w : Fin k → Bool, (if Good m (k+1) r (s+1) (Fin.snoc w true) then 1 else 0))
          = branchingPaths m k r s := by
        rw [bp_eq]
        refine Finset.sum_congr rfl fun w _ => ?_
        have : Good m (k+1) r (s+1) (Fin.snoc w true) ↔ Good m k r s w := by
          rw [good_snoc]; unfold Good; simp only [if_true]
          constructor
          · rintro ⟨_, a, b⟩; exact ⟨by omega, b⟩
          · rintro ⟨a, b⟩; exact ⟨by omega, by omega, b⟩
        simp only [this]
      rw [hz, ih s (by omega)]
      have a : ((s+1:ℕ):ℤ) - r - 1 = (s:ℤ) - r := by push_cast; ring
      have b : (m:ℤ)+k-r-((s+1:ℕ):ℤ)+2 = (m:ℤ)+k-r-(s:ℤ)+1 := by push_cast; ring
      rw [a, b]

/-- PDF pp.13–14, Eq.(67): actual valid-box-addition path count, not a definition by formula. -/
theorem _root_.solution (m k r t : ℕ) (hr : 2*r ≤ m) (ht : 2*t ≤ m+k)
    (hcontainLower : r ≤ t) (hcontainUpper : m-r ≤ m+k-t) :
    (branchingPaths m k r t : ℝ) = branchingExpression m k r t  := by
  rw [main m r hr k t (by omega)]
  unfold branchingExpression
  congr 2


end QAlgorithms.Papers.Independent.Extend50.P17

end

