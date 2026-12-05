-- Prove2me | solution 1 for PvsNP.distinct_delimiter_gaps_le_grammar_size
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T01:39:54.94759+00:00
-- url     : https://prove2.me/submissions/9f2c6205-689b-428e-8e14-c2a2511ea2ae

import Mathlib

set_option autoImplicit false

namespace PvsNP.MarkerTransferGapGrammar

/-- Two consecutive delimiters separated by n copies of the other letter. -/
def gap (n : ℕ) : List Bool := true :: (List.replicate n false ++ [true])

private def leading : List Bool → ℕ
  | false :: xs => leading xs + 1
  | _ => 0

private theorem leading_delimited (n : ℕ) (tail : List Bool) :
    leading (List.replicate n false ++ true :: tail) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, leading, ih]

/-- A nonempty crossing between two consecutive delimiters determines a unique length. -/
private theorem crossing_gap {n : ℕ} {pre u v post : List Bool}
    (hu : u ≠ []) (hv : v ≠ []) (split : gap n = u ++ v) :
    n = leading (pre ++ u).reverse + leading (v ++ post) := by
  have huLen : 0 < u.length := List.length_pos_iff.mpr hu
  have hvLen : 0 < v.length := List.length_pos_iff.mpr hv
  have hlen := congrArg List.length split
  simp [gap] at hlen
  let a := u.length - 1
  let b := n - a
  have hab : a + b = n := by dsimp [a, b]; omega
  have hlenU : (true :: List.replicate a false).length = u.length := by
    simp [a]
    omega
  have canonical : gap n =
      (true :: List.replicate a false) ++ (List.replicate b false ++ [true]) := by
    simp [gap, ← List.append_assoc, hab]
  obtain ⟨heqU, heqV⟩ := (List.append_eq_append_iff_of_size_eq_left hlenU).mp
    (canonical.symm.trans split)
  rw [← heqU, ← heqV]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.singleton_append, leading_delimited]
  exact hab.symm

private theorem gap_append {n : ℕ} {l r : List Bool} (occurs : gap n <:+: l ++ r) :
    gap n <:+: l ∨ gap n <:+: r ∨ n = leading l.reverse + leading r := by
  obtain ⟨pre, post, h⟩ := occurs
  rcases List.append_eq_append_iff.mp (show pre ++ (gap n ++ post) = l ++ r by
    simpa only [List.append_assoc] using h) with ⟨u, hl, hs⟩ | ⟨v, _, hr⟩
  · rcases List.append_eq_append_iff.mp hs.symm with ⟨v, hg, hr⟩ | ⟨extra, hu, _⟩
    · by_cases hu : u = []
      · right
        left
        have heq : gap n = v := by simpa [hu] using hg
        exact ⟨[], post, by simpa [heq] using hr.symm⟩
      · by_cases hv : v = []
        · left
          exact ⟨pre, [], by simpa [hv, hg] using hl.symm⟩
        · exact Or.inr (Or.inr (by rw [hl, hr]; exact crossing_gap hu hv hg))
    · left
      exact ⟨pre, extra, by rw [hl, hu, List.append_assoc]⟩
  · right
    left
    exact ⟨v, post, by simpa only [List.append_assoc] using hr.symm⟩

/-- Each distinct consecutive-delimiter gap needs a grammar split. The
binary grammar is indexed in dependency order and may contain empty terminals. -/
theorem distinct_gaps_le_grammar (g : ℕ)
    (expand : Fin g → List Bool) (leftChild rightChild : Fin g → Fin g)
    (rule : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i))
    (root : Fin g) (gaps : Finset ℕ)
    (contains : ∀ n ∈ gaps, gap n <:+: expand root) :
    gaps.card ≤ g := by
  let boundary (i : Fin g) := leading (expand (leftChild i)).reverse + leading (expand (rightChild i))
  let candidates : Finset ℕ := Finset.univ.image boundary
  have chooseBoundary (n : ℕ) (i : Fin g) (occurs : gap n <:+: expand i) : n ∈ candidates := by
    generalize index : i.val = j
    induction j using Nat.strong_induction_on generalizing i with
    | h j ih =>
      rcases rule i with terminal | ⟨ll, rr, eq⟩
      · have tooShort := occurs.length_le
        simp [gap] at tooShort
        omega
      · rw [eq] at occurs
        rcases gap_append occurs with inLeft | inRight | crossing
        · exact ih (leftChild i).val (index ▸ ll) (leftChild i) inLeft rfl
        · exact ih (rightChild i).val (index ▸ rr) (rightChild i) inRight rfl
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, crossing.symm⟩
  calc
    gaps.card ≤ candidates.card :=
      Finset.card_le_card (fun n hn => chooseBoundary n root (contains n hn))
    _ ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_image_le
    _ = g := by simp

end PvsNP.MarkerTransferGapGrammar

theorem solution (g : ℕ)
    (expand : Fin g → List Bool) (leftChild rightChild : Fin g → Fin g)
    (rule : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i))
    (root : Fin g) (gaps : Finset ℕ)
    (contains : ∀ n ∈ gaps, (true :: (List.replicate n false ++ [true])) <:+: expand root) :
    gaps.card ≤ g :=
  PvsNP.MarkerTransferGapGrammar.distinct_gaps_le_grammar g expand leftChild rightChild rule root gaps contains
