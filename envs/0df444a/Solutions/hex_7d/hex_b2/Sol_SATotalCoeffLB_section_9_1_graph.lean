-- Prove2me | solution 1 for SATotalCoeffLB.section_9_1_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:42.669929+00:00
-- url     : https://prove2.me/submissions/37eea82d-0a85-4753-be57-b2eca15df3c8

import Mathlib
import Definitions.hex_55.hex_12.Def_SATotalCoeffLB_Pair

open SATotalCoeffLB

namespace SolCGraph

def jv (n : ℕ) (i : ℕ) (d : ℕ) : ℕ := if i + d + 1 < n then i + d + 1 else i + d + 1 - n

theorem jv_lt {n i d : ℕ} (hn : 9 ≤ n) (hi : i < n) (hd : d < 4) : jv n i d < n := by
  unfold jv; split_ifs <;> omega

theorem jv_ne {n i d : ℕ} (hn : 9 ≤ n) (hi : i < n) (hd : d < 4) : jv n i d ≠ i := by
  unfold jv; split_ifs <;> omega

noncomputable def edge (n : ℕ) (hn : 9 ≤ n) (p : Fin n × Fin 4) : Pair n :=
  let j : Fin n := ⟨jv n p.1.val p.2.val, jv_lt hn p.1.2 p.2.2⟩
  if h : p.1 < j then ⟨(p.1, j), h⟩
  else ⟨(j, p.1), lt_of_le_of_ne (not_lt.1 h) (fun e => jv_ne hn p.1.2 p.2.2 (congrArg Fin.val e))⟩

theorem edge_vals (n : ℕ) (hn : 9 ≤ n) (p : Fin n × Fin 4) :
    ((edge n hn p).1.1.val = p.1.val ∧ (edge n hn p).1.2.val = jv n p.1.val p.2.val) ∨
    ((edge n hn p).1.2.val = p.1.val ∧ (edge n hn p).1.1.val = jv n p.1.val p.2.val) := by
  unfold edge
  dsimp only
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem edge_inj (n : ℕ) (hn : 9 ≤ n) : Function.Injective (edge n hn) := by
  intro p q hpq
  have h1 := congrArg (fun e : Pair n => e.1.1.val) hpq
  have h2 := congrArg (fun e : Pair n => e.1.2.val) hpq
  try simp only at h1 h2
  have hp1 := p.1.2; have hp2 := p.2.2; have hq1 := q.1.2; have hq2 := q.2.2
  have ep := edge_vals n hn p
  have eq := edge_vals n hn q
  have key : p.1.val = q.1.val ∧ p.2.val = q.2.val := by
    unfold jv at ep eq
    rcases ep with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases eq with ⟨c, d⟩ | ⟨c, d⟩ <;>
      split_ifs at b d <;> omega
  exact Prod.ext (Fin.ext key.1) (Fin.ext key.2)

theorem deg_le (n : ℕ) (hn : 9 ≤ n) (v : Fin n) :
    ((Finset.univ.filter fun p : Fin n × Fin 4 =>
      (edge n hn p).1.1 = v ∨ (edge n hn p).1.2 = v)).card ≤ 8 := by
  have hsub : (Finset.univ.filter fun p : Fin n × Fin 4 =>
      (edge n hn p).1.1 = v ∨ (edge n hn p).1.2 = v) ⊆
      (Finset.univ.filter fun p : Fin n × Fin 4 => p.1 = v) ∪
      (Finset.univ.filter fun p : Fin n × Fin 4 => jv n p.1.val p.2.val = v.val) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
    have ep := edge_vals n hn p
    rcases hp with h | h <;> rcases ep with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (Fin.ext (by rw [← a, h]))
    · exact Or.inr (by rw [← b, h])
    · exact Or.inr (by rw [← b, h])
    · exact Or.inl (Fin.ext (by rw [← a, h]))
  have hA : (Finset.univ.filter fun p : Fin n × Fin 4 => p.1 = v).card ≤ 4 := by
    have := Finset.card_le_card_of_injOn (fun p : Fin n × Fin 4 => p.2)
      (s := Finset.univ.filter fun p : Fin n × Fin 4 => p.1 = v) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        intro p hp q hq h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
        exact Prod.ext (hp.trans hq.symm) h)
    simpa using this
  have hB : (Finset.univ.filter fun p : Fin n × Fin 4 => jv n p.1.val p.2.val = v.val).card ≤ 4 := by
    have := Finset.card_le_card_of_injOn (fun p : Fin n × Fin 4 => p.2)
      (s := Finset.univ.filter fun p : Fin n × Fin 4 => jv n p.1.val p.2.val = v.val) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
        intro p hp q hq h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
        have h' : p.2.val = q.2.val := congrArg Fin.val h
        have hp1 := p.1.2; have hq1 := q.1.2; have hp2 := p.2.2
        have : p.1.val = q.1.val := by
          unfold jv at hp hq; split_ifs at hp hq <;> omega
        exact Prod.ext (Fin.ext this) h)
    simpa using this
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 4 + 4 := Nat.add_le_add hA hB

end SolCGraph

open SolCGraph in
theorem solution :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ E : Finset (Pair ((m + 3) / 4)), E.card = m ∧
      ∀ v : Fin ((m + 3) / 4), (E.filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ 8 := by
  classical
  refine ⟨36, fun m hm => ?_⟩
  set n := (m + 3) / 4 with hn_def
  have hn : 9 ≤ n := by omega
  set E0 : Finset (Pair n) := Finset.univ.image (edge n hn) with hE0
  have hcard : E0.card = 4 * n := by
    rw [hE0, Finset.card_image_of_injective _ (edge_inj n hn)]
    simp [mul_comm]
  have hm4 : m ≤ E0.card := by rw [hcard]; omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hm4
  refine ⟨E, hEcard, fun v => ?_⟩
  calc (E.filter fun e => e.1.1 = v ∨ e.1.2 = v).card
      ≤ (E0.filter fun e => e.1.1 = v ∨ e.1.2 = v).card := Finset.card_le_card (Finset.filter_subset_filter _ hEsub)
    _ = ((Finset.univ.filter fun p : Fin n × Fin 4 =>
          (edge n hn p).1.1 = v ∨ (edge n hn p).1.2 = v).image (edge n hn)).card := by
        rw [hE0, Finset.filter_image]
    _ ≤ _ := Finset.card_image_le
    _ ≤ 8 := deg_le n hn v
