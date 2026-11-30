-- Prove2me | solution 1 for DetStreamClique.MaxClique.Counting.exists_ramsey_graph
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:20:52.471045+00:00
-- url     : https://prove2.me/submissions/dc3036bf-da99-4046-94c0-27b6451e0e97

import Mathlib
import Definitions.hex_05.hex_0b.Def_DetStreamClique_MaxClique_Graphs

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Aux_F5

abbrev E2 (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

def graphOf {n : ℕ} (c : E2 n → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∀ e : E2 n, e.1 = {i, j} → c e = true
  symm := ⟨by
    intro i j ⟨h, hc⟩
    refine ⟨h.symm, fun e he => hc e ?_⟩
    rw [he, Finset.pair_comm]⟩
  loopless := ⟨by intro i ⟨h, _⟩; exact h rfl⟩

def bad {n : ℕ} (S : Finset (Fin n)) (b : Bool) : Finset (E2 n → Bool) :=
  Finset.univ.filter (fun c => ∀ e : E2 n, e.1 ⊆ S → c e = b)

lemma bad_eq {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    bad S b = Fintype.piFinset (fun e : E2 n => if e.1 ⊆ S then ({b} : Finset Bool) else Finset.univ) := by
  ext c
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h e
    split_ifs with he
    · simp [h e he]
    · simp
  · intro h e he
    have := h e
    rw [if_pos he] at this
    simpa using this

lemma card_P {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun e : E2 n => e.1 ⊆ S)).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_powersetCard.2 ⟨he, e.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro s hs
    have hs' := Finset.mem_powersetCard.1 hs
    exact ⟨⟨s, hs'.2⟩, by simp [hs'.1], rfl⟩

lemma card_bad_mul {n : ℕ} (S : Finset (Fin n)) (b : Bool) :
    (bad S b).card * 2 ^ (S.card.choose 2) = 2 ^ (Fintype.card (E2 n)) := by
  rw [bad_eq, Fintype.card_piFinset, ← card_P]
  have h1 : ∀ e : E2 n, ((if e.1 ⊆ S then ({b} : Finset Bool) else Finset.univ).card)
      = if e.1 ⊆ S then 1 else 2 := by
    intro e; split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
  rw [← pow_add, add_comm, Finset.card_filter_add_card_filter_not]
  rfl

lemma core (n t : ℕ) (h : 2 * n.choose t < 2 ^ (t.choose 2)) :
    ∃ G : SimpleGraph (Fin n),
      (∀ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) → U.card < t) ∧
      (∀ U : Finset (Fin n), Gᶜ.IsClique (U : Set (Fin n)) → U.card < t) := by
  set N := Fintype.card (E2 n)
  let Bad : Finset (E2 n → Bool) :=
    ((Finset.univ : Finset (Fin n)).powersetCard t ×ˢ (Finset.univ : Finset Bool)).biUnion
      (fun p => bad p.1 p.2)
  have hK : ∀ S : Finset (Fin n), S.card = t → ∀ b, (bad S b).card * 2 ^ (t.choose 2) = 2 ^ N := by
    intro S hS b; rw [← hS]; exact card_bad_mul S b
  have hsum : (Bad.card) * 2 ^ (t.choose 2) ≤ (n.choose t * 2) * 2 ^ N := by
    calc Bad.card * 2 ^ (t.choose 2)
        ≤ (∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard t ×ˢ (Finset.univ : Finset Bool)),
            (bad p.1 p.2).card) * 2 ^ (t.choose 2) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard t ×ˢ (Finset.univ : Finset Bool)),
            2 ^ N := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro p hp
          have := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).1).2
          exact hK p.1 this p.2
      _ = (n.choose t * 2) * 2 ^ N := by
          simp [Finset.card_product, Finset.card_powersetCard]
  have hlt : Bad.card < (Finset.univ : Finset (E2 n → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    have h2 : (n.choose t * 2) * 2 ^ N < 2 ^ N * 2 ^ (t.choose 2) := by
      rw [mul_comm (2 ^ N)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos N)
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hsum h2)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have key : ∀ (b : Bool) (H : SimpleGraph (Fin n)),
      (∀ i j : Fin n, H.Adj i j → ∀ e : E2 n, e.1 = {i, j} → c e = b) →
      ∀ U : Finset (Fin n), H.IsClique (U : Set (Fin n)) → U.card < t := by
    intro b H hH U hU
    by_contra hge
    push Not at hge
    obtain ⟨S, hSU, hS⟩ := Finset.exists_subset_card_eq hge
    apply hc
    refine Finset.mem_biUnion.2 ⟨(S, b), ?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩,
        Finset.mem_univ _⟩
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      obtain ⟨i, j, hij, hije⟩ := Finset.card_eq_two.1 e.2
      have hi : i ∈ U := hSU (he (by rw [hije]; simp))
      have hj : j ∈ U := hSU (he (by rw [hije]; simp))
      exact hH i j (hU hi hj hij) e hije
  refine ⟨graphOf c, key true _ ?_, key false _ ?_⟩
  · intro i j hadj e he
    exact hadj.2 e he
  · intro i j hadj e he
    rw [SimpleGraph.compl_adj] at hadj
    obtain ⟨hij, hn⟩ := hadj
    have : ¬ (c e = true) := by
      intro hce
      apply hn
      refine ⟨hij, fun e' he' => ?_⟩
      have : e' = e := Subtype.ext (he'.trans he.symm)
      rw [this]; exact hce
    simpa using this

lemma arith (n t : ℕ) (hn : 2 ≤ n) (h : n ^ 3 < 2 ^ t) : 2 * n.choose t < 2 ^ (t.choose 2) := by
  by_cases htn : n < t
  · rw [Nat.choose_eq_zero_of_lt htn]; simp
  push Not at htn
  have ht5 : 5 ≤ t := by
    by_contra h5
    push Not at h5
    have h16 : 2 ^ t ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_cases hn3 : 3 ≤ n
    · have : 3 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn3 3
      omega
    · have hn2 : n = 2 := by omega
      subst hn2
      have : 2 ^ 3 < 2 ^ t := by simpa using h
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      omega
  have h2 : 2 * t.choose 2 = t * (t - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
  have hq : 3 + t * t ≤ 3 * t.choose 2 := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 5 := ⟨t - 5, by omega⟩
    have : s + 5 - 1 = s + 4 := by omega
    rw [this] at h2
    nlinarith
  have hC : n.choose t ≤ n ^ t := Nat.choose_le_pow n t
  have hcube : (2 * n.choose t) ^ 3 < (2 ^ (t.choose 2)) ^ 3 := by
    calc (2 * n.choose t) ^ 3 = 8 * (n.choose t) ^ 3 := by ring
      _ ≤ 8 * (n ^ t) ^ 3 := by
          have := Nat.pow_le_pow_left hC 3
          omega
      _ = 8 * (n ^ 3) ^ t := by ring
      _ < 8 * (2 ^ t) ^ t := by
          have := Nat.pow_lt_pow_left h (show t ≠ 0 by omega)
          omega
      _ = 2 ^ (3 + t * t) := by ring
      _ ≤ 2 ^ (3 * t.choose 2) := Nat.pow_le_pow_right (by norm_num) hq
      _ = (2 ^ (t.choose 2)) ^ 3 := by ring
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube

end DetStreamClique.MaxClique.Aux_F5

open DetStreamClique.MaxClique in
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ G : Graph n,
      (∀ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) →
        (U.card : ℝ) ≤ 3 * Real.logb 2 (n : ℝ)) ∧
      (∀ U : Finset (Fin n), Gᶜ.IsClique (U : Set (Fin n)) →
        (U.card : ℝ) ≤ 3 * Real.logb 2 (n : ℝ)) := by
  set x : ℝ := 3 * Real.logb 2 (n : ℝ) with hx
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := by
    have : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set t := ⌊x⌋₊ + 1 with ht
  have hxt : x < (t : ℝ) := by
    rw [ht]; push_cast; exact Nat.lt_floor_add_one x
  have hpow : n ^ 3 < 2 ^ t := by
    have h1 : Real.logb 2 ((n : ℝ) ^ 3) < (t : ℝ) := by
      rw [Real.logb_pow]; push_cast; linarith
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h1
    exact_mod_cast h1
  obtain ⟨G, h1, h2⟩ := Aux_F5.core n t (Aux_F5.arith n t hn hpow)
  have fin : ∀ U : Finset (Fin n), U.card < t → (U.card : ℝ) ≤ x := by
    intro U hU
    have : U.card ≤ ⌊x⌋₊ := by omega
    calc (U.card : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ x := Nat.floor_le hx0
  exact ⟨G, fun U hU => fin U (h1 U hU), fun U hU => fin U (h2 U hU)⟩
