-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.heapUpdatePath_marks
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:44:32.728109+00:00
-- url     : https://prove2.me/submissions/7a740794-82ec-479f-8a26-8d3a9bb283ca

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Enumerating active leaves in heap order preserves the order of dense
edge indices, including distinct edges with identical endpoints. -/
private theorem activeTreeLeaves_eq_filter_range (alive : ℕ → Bool) (depth node : ℕ) :
    activeTreeLeaves alive depth node =
      (List.range' (2^depth*node) (2^depth)).filter alive := by
  induction depth generalizing node with
  | zero =>
    by_cases h : alive node = true <;> simp [activeTreeLeaves,h]
  | succ d ih =>
    rw [activeTreeLeaves,ih,ih,← List.filter_append]
    congr 1
    rw [show 2^d*(2*node+1) = 2^d*(2*node)+2^d by ring,List.range'_append_1]
    congr 1 <;> ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_le {node x : ℕ} (hx : x ∈ heapUpdatePath node) : x ≤ node := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hx
    split at hx
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact le_rfl
      · exact (ih (n/2) (by omega) ht).trans (by omega)

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- At a fixed level, the ancestor on the update path is exactly the node
whose interval contains the leaf. -/
private theorem heapUpdatePath_level (d q node leaf : ℕ) (hq : 0 < q)
    (hn : q ≤ node) (hn' : node < 2*q)
    (hl : 2^d*q ≤ leaf) (hl' : leaf < 2^d*(2*q)) :
    node ∈ heapUpdatePath leaf ↔ 2^d*node ≤ leaf ∧ leaf < 2^d*(node+1) := by
  induction d generalizing leaf with
  | zero =>
    simp only [pow_zero,one_mul] at *
    rw [heapUpdatePath,if_neg (by omega),List.mem_cons]
    constructor
    · rintro (rfl | ht)
      · omega
      · have := heapUpdatePath_le ht
        omega
    · intro h
      exact Or.inl (by omega)
  | succ d ih =>
    simp only [pow_succ',Nat.mul_assoc] at hl hl' ⊢
    have hq' : 0 < 2^d*q := Nat.mul_pos (by positivity) hq
    have hq1 : q ≤ 2^d*q := by
      simpa using Nat.mul_le_mul_right q (Nat.one_le_pow d 2 (by decide))
    rw [heapUpdatePath,if_neg (by omega),List.mem_cons]
    have hne : node ≠ leaf := by omega
    simp only [hne,false_or]
    rw [ih (leaf/2) (by omega) (by omega)]
    omega

/-- Decrementing a live leaf visits precisely the local counts that change. -/
theorem _root_.solution (alive : ℕ → Bool) (leaf d q node : ℕ)
    (hlive : alive leaf = true) (hq : 0 < q) (hn : q ≤ node) (hn' : node < 2*q)
    (hl : 2^d*q ≤ leaf) (hl' : leaf < 2^d*(2*q)) :
    MarksActiveAncestors alive leaf (heapUpdatePath leaf) d node := by
  induction d generalizing q node with
  | zero =>
    change node ∈ heapUpdatePath leaf ↔ leaf ∈ activeTreeLeaves alive 0 node
    rw [heapUpdatePath_level 0 q node leaf hq hn hn' hl hl']
    simp [activeTreeLeaves]
    by_cases h : leaf = node <;> simp_all <;> omega
  | succ d ih =>
    constructor
    · rw [heapUpdatePath_level (d+1) q node leaf hq hn hn' hl hl',
          activeTreeLeaves_eq_filter_range,List.mem_filter,List.mem_range'_1]
      simp [hlive,Nat.mul_add]
    · rw [pow_succ,Nat.mul_assoc] at hl hl'
      constructor
      all_goals
        apply ih (2*q) _ (by omega) (by omega) (by omega) hl
        exact hl'

end AdaptiveRefresh.Main.RAMImplementation

end


