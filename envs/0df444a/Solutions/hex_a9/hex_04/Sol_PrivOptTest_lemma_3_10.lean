-- Prove2me | solution 1 for PrivOptTest.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T01:27:38.333411+00:00
-- url     : https://prove2.me/submissions/52244188-0959-4072-b417-5af2193db195

import Mathlib
import Definitions.hex_d9.hex_98.Def_PrivOptTest_Trie

open PrivOptTest

namespace P2MHole01_8d04178e
lemma divHalf_div (x q d : ℕ) (hd : 0 < d) (h : x / d = q) : x / (2 * d) = q / 2 := by
  have hx : x = d * q + x % d := by
    have := Nat.div_add_mod x d
    rw [h] at this
    omega
  have hmod : x % d < d := Nat.mod_lt x hd
  have hmod0 : 0 ≤ x % d := Nat.zero_le _
  have hd2 : d < 2 * d := by omega
  by_cases hq0 : q % 2 = 0
  · -- q even
    have hqe : q = 2 * (q / 2) := by
      have := Nat.div_add_mod q 2
      rw [hq0] at this
      omega
    have hcalc : x = (q / 2) * (2 * d) + x % d := by nlinarith [hx, hqe]
    have hr : x % d < 2 * d := by omega
    refine Nat.div_eq_of_lt_le ?_ ?_
    · nlinarith [hcalc, hmod0]
    · nlinarith [hcalc, hr]
  · -- q odd
    have hq1 : q % 2 = 1 := by
      have := Nat.mod_lt q (by norm_num : 0 < 2)
      omega
    have hqe : q = 2 * (q / 2) + 1 := by
      have := Nat.div_add_mod q 2
      rw [hq1] at this
      omega
    have hcalc : x = (q / 2) * (2 * d) + (d + x % d) := by nlinarith [hx, hqe]
    have hr : d + x % d < 2 * d := by omega
    refine Nat.div_eq_of_lt_le ?_ ?_
    · nlinarith [hcalc, hmod0]
    · nlinarith [hcalc, hr]

lemma countP_mono {A : List ℕ} {p p' : ℕ → Bool} (h : ∀ x, p x → p' x) :
    A.countP p ≤ A.countP p' := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    by_cases hpx : p x
    · simp [hpx]
      have hpx' : p' x := h x hpx
      simp [hpx']
      exact ih
    · simp [hpx]
      refine Nat.le_trans ih ?_
      by_cases hp'x : p' x
      · simp [hp'x]
      · simp [hp'x]

theorem solution {b ℓ : ℕ} (h : ℓ + (1 : ℕ) ≤ b) (A : List ℕ) (q : ℕ) :
  nodeCount b (ℓ + (1 : ℕ)) A q ≤ nodeCount b ℓ A (q / (2 : ℕ)) := by
  have hd : 0 < 2 ^ (b - (ℓ + 1)) := Nat.pow_pos (by norm_num)
  have hsub : b - ℓ = (b - (ℓ + 1)) + 1 := by omega
  have hpow : 2 ^ (b - ℓ) = 2 * 2 ^ (b - (ℓ + 1)) := by
    rw [hsub, Nat.pow_succ]
    ring
  rw [nodeCount, nodeCount]
  apply countP_mono
  intro x hpx
  have hpxP : prefixOf b (ℓ + 1) x = q := decide_eq_true_iff.mp hpx
  have hpx' : x / 2 ^ (b - (ℓ + 1)) = q := by
    rw [prefixOf] at hpxP
    exact hpxP
  have hdec' : x / (2 * 2 ^ (b - (ℓ + 1))) = q / 2 :=
    divHalf_div x q (2 ^ (b - (ℓ + 1))) hd hpx'
  have hdecP : prefixOf b ℓ x = q / 2 := by
    rw [prefixOf, hpow]
    exact hdec'
  exact decide_eq_true_iff.mpr hdecP
end P2MHole01_8d04178e

-- riskiest
/-- A record whose depth-`(ℓ+1)` prefix is `q` has depth-`ℓ` prefix `q/2`, so the
depth-`(ℓ+1)` node `q` holds at most as many records of `A` as its depth-`ℓ` parent
`q/2` (no promise or record bounds needed). This is the core splitting step of the
proof of Lemma 3.10. -/
lemma node_count_child_le_parent {b ℓ : ℕ} (h : ℓ + 1 ≤ b) (A : List ℕ) (q : ℕ) :
    nodeCount b (ℓ + 1) A q ≤ nodeCount b ℓ A (q / 2) := by
  (first | exact P2MHole01_8d04178e.solution h A q | (apply P2MHole01_8d04178e.solution <;> assumption))

namespace P2MHole02_a33098c5
/-- At depth 0, every record below `2^b` has prefix `0`, so the count of records with
prefix `x / 2^b = 0` (i.e. with `x < 2^b`) is the whole list. -/
private lemma countP_all_zero {b : ℕ} (A : List ℕ) (h : ∀ x ∈ A, x < 2 ^ b) :
    A.countP (fun x => x < 2 ^ b) = A.length := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    have hx0 : x < 2 ^ b := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < 2 ^ b := by
      intro y hy
      exact h y (List.mem_cons_of_mem x hy)
    simp [ih hxs, List.length_cons, List.countP_cons, if_pos hx0]

theorem solution {b : ℕ} (A B : List ℕ) (hA : ∀ x ∈ A, x < (2 : ℕ) ^ b) (hB : ∀ x ∈ B, x < (2 : ℕ) ^ b) :
  commonMax b (0 : ℕ) A B = min A.length B.length := by
  simp only [commonMax, nodeCount, prefixOf, Nat.sub_zero]
  have hA0 : A.countP (fun x => x < 2 ^ b) = A.length := countP_all_zero A hA
  have hB0 : B.countP (fun x => x < 2 ^ b) = B.length := countP_all_zero B hB
  simp [hA0, hB0, pow_zero, Finset.range_one, Finset.sup_const]
end P2MHole02_a33098c5

/-- At depth 0 the single node `0` holds every record below `2^b`, so the max-min
over the depth-0 nodes is `min |A| |B|` (no promise needed). -/
lemma commonMax_zero_depth {b : ℕ} (A B : List ℕ) (hA : ∀ x ∈ A, x < 2 ^ b)
    (hB : ∀ x ∈ B, x < 2 ^ b) :
    commonMax b 0 A B = min A.length B.length := by
  (first | exact P2MHole02_a33098c5.solution A B hA hB | (apply P2MHole02_a33098c5.solution <;> assumption))

namespace P2MHole03_c41849c1
theorem solution {b : ℕ} (A B : List ℕ) (h : Promise A B) (p : ℕ) :
  min (nodeCount b b A p) (nodeCount b b B p) = (0 : ℕ) := by
  -- at depth b the prefix is the whole record, so the node count is just
  -- the number of occurrences of `p` in the list
  have hA : nodeCount b b A p = A.count p := by
    simp [nodeCount, prefixOf, pow_zero, Nat.div_one, List.count]
    apply List.countP_congr
    intro x hx
    by_cases h : x = p <;> simp [h]
  have hB : nodeCount b b B p = B.count p := by
    simp [nodeCount, prefixOf, pow_zero, Nat.div_one, List.count]
    apply List.countP_congr
    intro x hx
    by_cases h : x = p <;> simp [h]
  -- min of two counts is zero exactly when one of the two lists lacks `p`
  rw [hA, hB]
  rw [Nat.min_eq_zero_iff]
  rw [List.count_eq_zero, List.count_eq_zero]
  -- the promise strictly separates A from B, so `p` cannot sit in both lists
  rcases h with hM | hF
  · by_contra hboth
    have ha : p ∈ A := by by_contra hna; exact hboth (Or.inl hna)
    have hb : p ∈ B := by by_contra hnb; exact hboth (Or.inr hnb)
    exact Nat.lt_irrefl p (hM p ha p hb)
  · by_contra hboth
    have ha : p ∈ A := by by_contra hna; exact hboth (Or.inl hna)
    have hb : p ∈ B := by by_contra hnb; exact hboth (Or.inr hnb)
    exact Nat.lt_irrefl p (hF p ha p hb)
end P2MHole03_c41849c1

/-- At depth `b` the nodes are single values, so under the promise (which keeps
`A` and `B` disjoint) every node's min-count `min |A^b_p|, |B^b_p|` is `0`. -/
lemma node_min_zero_full_depth {b : ℕ} (A B : List ℕ) (h : Promise A B) (p : ℕ) :
    min (nodeCount b b A p) (nodeCount b b B p) = 0 := by
  (first | exact P2MHole03_c41849c1.solution A B h p | (apply P2MHole03_c41849c1.solution <;> assumption))

/-- **Lemma 3.10** (escaped points, p.17). Under the promise, for two datasets of size `n` the
function `F(ℓ) = n − max_{p∈{0,1}^ℓ} min{|A^ℓ_p|, |B^ℓ_p|}` is non-decreasing on `0, …, b`, with
`F(0) = 0` and `F(b) = n`.
Source: Haghifam, Patel, Blum, Fanti, Ziani, *Should We Combine Our Data?*, arXiv:2611.03599 (manuscript sha256 4ac94dcf…), Lemma 3.10, p.17.

**Formalization Note.** `F` is `escaped n b ℓ A B`; the minimum is over node cardinalities, as in the
proof. Records are integers below `2^b`; the promise is `Promise A B` (Lemma 3.8). The paper's domain
`[b]` is read as `0, …, b`, since the lemma asserts `F(0) = 0`. -/
theorem solution (b n : ℕ) (A B : List ℕ) (hAl : A.length = n) (hBl : B.length = n)
    (hA : ∀ x ∈ A, x < 2 ^ b) (hB : ∀ x ∈ B, x < 2 ^ b) (h : Promise A B) :
    (∀ ℓ, ℓ + 1 ≤ b → escaped n b ℓ A B ≤ escaped n b (ℓ + 1) A B) ∧
      escaped n b 0 A B = 0 ∧ escaped n b b A B = n := by
  refine ⟨?mono, ?zero, ?full⟩
  · intro ℓ h
    have hdec : commonMax b (ℓ + 1) A B ≤ commonMax b ℓ A B := by
      dsimp [commonMax]
      apply Finset.sup_le
      intro q hq
      have hq2in : q / 2 ∈ Finset.range (2 ^ ℓ) := by
        rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [Nat.pow_succ] using Finset.mem_range.mp hq
      have hsplit : min (nodeCount b (ℓ + 1) A q) (nodeCount b (ℓ + 1) B q) ≤
          min (nodeCount b ℓ A (q / 2)) (nodeCount b ℓ B (q / 2)) :=
        min_le_min (node_count_child_le_parent h A q) (node_count_child_le_parent h B q)
      let f := fun (p : ℕ) => min (nodeCount b ℓ A p) (nodeCount b ℓ B p)
      have hsup : f (q / 2) ≤ (Finset.range (2 ^ ℓ)).sup f := Finset.le_sup hq2in
      exact le_trans hsplit hsup
    simpa [escaped] using Nat.sub_le_sub_left hdec n
  · have hz' : commonMax b 0 A B = n := by
      rw [commonMax_zero_depth A B hA hB, hAl, hBl]
      simp [min_self]
    simp [escaped, hz']
  · have hf : commonMax b b A B = 0 := by
      dsimp [commonMax]
      rw [Finset.sup_eq_zero]
      intro p _
      exact node_min_zero_full_depth A B h p
    simp [escaped, hf]
