-- Prove2me | solution 1 for AnholcerEtAl2026.rounds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:38:20.791153+00:00
-- url     : https://prove2.me/submissions/ee417f85-cd71-40b6-84d9-0a9c268bc673

import Theorems.hex_ad.hex_26.Thm_AnholcerEtAl2026_balanced_blocks
import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AnholcerEtAl2026
open Finset

private abbrev BalancedBlocks :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) (i j : Fin n),
    G.Adj i j → ∀ (W0 : List (Fin n)) (T : ℕ), 2 ≤ T →
    ∀ (B : ℕ → List (Fin n)) (a : ℕ → ℕ),
      (∀ t ∈ Icc 1 T, ∀ x, (B t).count x = a t) → (∀ t ∈ Icc 1 T, 1 ≤ a t) →
      2 * n * a T ≤ (n - 2) * ∑ t ∈ Icc 1 (T - 2), a t →
      ¬ Universal G (W0 ++ ((List.range T).map fun t => B (t + 1)).flatten)

private theorem rounds_of_blocks (hblocks : BalancedBlocks) {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : ∃ i j, G.Adj i j) (W0 : List (Fin n)) :
    (∀ (T : ℕ) (R : ℕ → List (Fin n)), (2 * n + (n - 2) - 1) / (n - 2) + 2 ≤ T →
      (∀ t ∈ Icc 1 T, (R t).Perm (List.finRange n)) →
      ¬ Universal G (W0 ++ ((List.range T).map fun t => R (t + 1)).flatten)) ∧
    (6 ≤ n → ∀ (T : ℕ) (R : ℕ → List (Fin n)), 5 ≤ T →
      (∀ t ∈ Icc 1 T, (R t).Perm (List.finRange n)) →
      ¬ Universal G (W0 ++ ((List.range T).map fun t => R (t + 1)).flatten)) ∧
    (∀ (A : ℕ) (B : ℕ → List (Fin n)) (a : ℕ → ℕ),
      (∀ t, 1 ≤ t → ∀ x, (B t).count x = a t) → (∀ t, 1 ≤ t → 1 ≤ a t ∧ a t ≤ A) →
      ¬ ∀ m, Universal G ((W0 ++ ((List.range m).map fun t => B (t + 1)).flatten).take m)) := by
  obtain ⟨i, j, hij⟩ := hG
  have hround (T : ℕ) (R : ℕ → List (Fin n)) (hT : 2 ≤ T)
      (hsize : 2 * n ≤ (n - 2) * (T - 2))
      (hR : ∀ t ∈ Icc 1 T, (R t).Perm (List.finRange n)) :
      ¬ Universal G (W0 ++ ((List.range T).map fun t => R (t + 1)).flatten) := by
    apply hblocks hn G i j hij W0 T hT R (fun _ => 1)
    · intro t ht x
      rw [(hR t ht).count_eq, List.count_finRange]
    · simp
    · simpa using hsize
  refine ⟨?_, ?_, ?_⟩
  · intro T R hT hR
    let c := (2 * n + (n - 2) - 1) / (n - 2)
    have hTc : c + 2 ≤ T := hT
    apply hround T R ((Nat.le_add_left 2 c).trans hTc) _ hR
    have hc : c ≤ T - 2 := by omega
    have hq := Nat.div_add_mod (2 * n + (n - 2) - 1) (n - 2)
    change (n - 2) * c + (2 * n + (n - 2) - 1) % (n - 2) = _ at hq
    have hr := Nat.mod_lt (2 * n + (n - 2) - 1) (show 0 < n - 2 by omega)
    have hlow : 2 * n ≤ (n - 2) * c := by omega
    exact hlow.trans (Nat.mul_le_mul_left _ hc)
  · intro hn₆ T R hT hR
    apply hround T R (by omega) _ hR
    have hlow : 2 * n ≤ (n - 2) * 3 := by omega
    exact hlow.trans (Nat.mul_le_mul_left _ (by omega))
  · intro A B a hB ha hprefix
    let T := 2 + 2 * n * A
    let blocks := fun m => ((List.range m).map fun t => B (t + 1)).flatten
    let word := W0 ++ blocks T
    have hT : 2 ≤ T := by omega
    have hsum : T - 2 ≤ ∑ t ∈ Icc 1 (T - 2), a t := by
      have h : (∑ _t ∈ Icc 1 (T - 2), (1 : ℕ)) ≤ ∑ t ∈ Icc 1 (T - 2), a t :=
        sum_le_sum fun t ht => (ha t (mem_Icc.mp ht).1).1
      simpa using h
    have hu : 2 * n * a T ≤ (n - 2) * ∑ t ∈ Icc 1 (T - 2), a t := calc
      2 * n * a T ≤ 2 * n * A := Nat.mul_le_mul_left _ (ha T (by omega)).2
      _ = T - 2 := by omega
      _ ≤ _ := hsum.trans (by
        simpa using Nat.mul_le_mul_right (∑ t ∈ Icc 1 (T - 2), a t) (show 1 ≤ n - 2 by omega))
    apply (hblocks hn G i j hij W0 T hT B a
      (fun t ht => hB t (mem_Icc.mp ht).1) (fun t ht => (ha t (mem_Icc.mp ht).1).1) hu)
    have hl (m : ℕ) : m ≤ (blocks m).length := by
      induction m with
      | zero => omega
      | succ m ih =>
        have hx : 1 ≤ (B (m + 1)).length := by
          let x : Fin n := ⟨0, by omega⟩
          have hcount := List.count_le_length (a := x) (l := B (m + 1))
          rw [hB _ (by omega)] at hcount
          exact (ha _ (by omega)).1.trans hcount
        have he : (blocks (m + 1)).length = (blocks m).length + (B (m + 1)).length := by
          simp [blocks, List.range_succ, List.flatten_append]
        omega
    have hle : T ≤ word.length := by
      simp only [word, List.length_append]
      exact (hl T).trans (Nat.le_add_left _ _)
    have hpre : word <+: W0 ++ blocks word.length := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨(((List.range s).map fun t => B (T + t + 1))).flatten, ?_⟩
      conv_rhs => rw [show word.length = T + s from hs]
      simp [word, blocks, List.range_add, List.append_assoc, List.map_map, Function.comp_def]
    change Universal G word
    rw [List.prefix_iff_eq_take.mp hpre]
    exact hprefix word.length

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

theorem _root_.solution {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (hG : ∃ i j, G.Adj i j)
    (W0 : List (Fin n)) :
    (∀ (T : ℕ) (R : ℕ → List (Fin n)), (2 * n + (n - 2) - 1) / (n - 2) + 2 ≤ T →
      (∀ t ∈ Icc 1 T, (R t).Perm (List.finRange n)) →
      ¬ Universal G (W0 ++ ((List.range T).map fun t => R (t + 1)).flatten)) ∧
    (6 ≤ n → ∀ (T : ℕ) (R : ℕ → List (Fin n)), 5 ≤ T →
      (∀ t ∈ Icc 1 T, (R t).Perm (List.finRange n)) →
      ¬ Universal G (W0 ++ ((List.range T).map fun t => R (t + 1)).flatten)) ∧
    (∀ (A : ℕ) (B : ℕ → List (Fin n)) (a : ℕ → ℕ),
      (∀ t, 1 ≤ t → ∀ x, (B t).count x = a t) → (∀ t, 1 ≤ t → 1 ≤ a t ∧ a t ≤ A) →
      ¬ ∀ m, Universal G ((W0 ++ ((List.range m).map fun t => B (t + 1)).flatten).take m)) := by
  exact rounds_of_blocks balanced_blocks hn G hG W0

end AnholcerEtAl2026
