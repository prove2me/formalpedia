-- Prove2me | solution 1 for LefebvreVariations.sidorenko_complete_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T19:05:51.649774+00:00
-- url     : https://prove2.me/submissions/92a16d0c-e5da-4fa8-95a9-b2217691c156

import Mathlib
import Definitions.hex_32.hex_fb.Def_TenChallenges_Sidorenko

set_option autoImplicit false

open Finset

namespace SidAux

variable {V : Type} [Fintype V] (G : SimpleGraph V)

open Classical in
/-- The number of common neighbours of the vertices `φ i`. -/
noncomputable def codeg {s : ℕ} (φ : Fin s → V) : ℕ :=
  (univ.filter fun w => ∀ i, G.Adj (φ i) w).card

open Classical in
/-- The number of neighbours of `w`. -/
noncomputable def deg (w : V) : ℕ := (univ.filter fun u => G.Adj u w).card

open Classical in
/-- Double counting: pairs (`s`-tuple, common neighbour). -/
theorem sum_codeg (s : ℕ) : ∑ φ : Fin s → V, codeg G φ = ∑ w : V, deg G w ^ s := by
  have h1 : ∀ φ : Fin s → V, codeg G φ = ∑ w : V, (if ∀ i, G.Adj (φ i) w then 1 else 0) := by
    intro φ
    unfold codeg
    rw [Finset.card_filter]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold deg
  rw [← Finset.card_filter, ← Fintype.card_piFinset_const]
  congr 1
  ext φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]

open Classical in
theorem sum_adj : ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) = ∑ w : V, deg G w := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold deg
  rw [Finset.card_filter]

open Classical in
/-- The inequality, in terms of the two counts. -/
theorem core (hn : 0 < Fintype.card V) (s t : ℕ) :
    ((∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) : ℕ) /
        (Fintype.card V : ℝ) ^ 2) ^ (s * t) ≤
      ((∑ φ : Fin s → V, codeg G φ ^ t : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ (s + t) := by
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 < n := by
    rw [hndef]
    exact_mod_cast hn
  set D : ℝ := ∑ w : V, (deg G w : ℝ) with hD
  have hA : ((∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) : ℕ) : ℝ) = D := by
    rw [sum_adj]
    push_cast
    rfl
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun w _ => Nat.cast_nonneg _
  have hcardfun : ∀ a : ℕ, ((univ : Finset (Fin a → V)).card : ℝ) = n ^ a := by
    intro a
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  rw [hA]
  rcases t with _ | b
  · -- `t = 0`: both sides are `1`
    have hone : ((∑ φ : Fin s → V, codeg G φ ^ 0 : ℕ) : ℝ) = n ^ s := by
      rw [← hcardfun s]
      simp
    rw [hone, add_zero, div_self (pow_ne_zero s hn0.ne'), Nat.mul_zero, pow_zero]
  rcases s with _ | a
  · -- `s = 0`: both sides are `1`
    have hc : ∀ φ : Fin 0 → V, codeg G φ = Fintype.card V := by
      intro φ
      unfold codeg
      simp
    have hone : ((∑ φ : Fin 0 → V, codeg G φ ^ (b + 1) : ℕ) : ℝ) = n ^ (b + 1) := by
      simp only [hc]
      simp [hndef]
    rw [hone, zero_add, div_self (pow_ne_zero _ hn0.ne'), Nat.zero_mul, pow_zero]
  · set Ss : ℝ := ∑ w : V, (deg G w : ℝ) ^ (a + 1) with hSs
    -- Jensen on the degrees
    have hJ2 : D ^ (a + 1) / n ^ a ≤ Ss := by
      have h := pow_sum_div_card_le_sum_pow (s := (univ : Finset V))
        (f := fun w => (deg G w : ℝ)) (fun _ _ => Nat.cast_nonneg _) a
      rwa [Finset.card_univ] at h
    -- Jensen on the codegrees
    have hJ1 := pow_sum_div_card_le_sum_pow (s := (univ : Finset (Fin (a + 1) → V)))
      (f := fun φ => (codeg G φ : ℝ)) (fun _ _ => Nat.cast_nonneg _) b
    have e1 : ∑ φ : Fin (a + 1) → V, (codeg G φ : ℝ) = Ss := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) (sum_codeg G (a + 1))
      push_cast at h
      exact h
    have e3 : ∑ φ : Fin (a + 1) → V, (codeg G φ : ℝ) ^ (b + 1) =
        ((∑ φ : Fin (a + 1) → V, codeg G φ ^ (b + 1) : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [e1, hcardfun (a + 1), e3] at hJ1
    have h1 : (D ^ (a + 1) / n ^ a) ^ (b + 1) ≤ Ss ^ (b + 1) :=
      pow_le_pow_left₀ (by positivity) hJ2 _
    have key : (D / n ^ 2) ^ ((a + 1) * (b + 1)) =
        (D ^ (a + 1) / n ^ a) ^ (b + 1) / (n ^ (a + 1)) ^ b / n ^ (a + 1 + (b + 1)) := by
      have l : (D / n ^ 2) ^ ((a + 1) * (b + 1)) =
          D ^ ((a + 1) * (b + 1)) / n ^ (2 * ((a + 1) * (b + 1))) := by
        rw [div_pow, ← pow_mul]
      have r : (D ^ (a + 1) / n ^ a) ^ (b + 1) / (n ^ (a + 1)) ^ b / n ^ (a + 1 + (b + 1)) =
          D ^ ((a + 1) * (b + 1)) / n ^ (2 * ((a + 1) * (b + 1))) := by
        rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_div, div_div, ← pow_add, ← pow_add]
        congr 2
        ring
      rw [l, r]
    rw [key]
    have hpos : 0 < n ^ (a + 1 + (b + 1)) := by positivity
    have hpos2 : 0 < (n ^ (a + 1)) ^ b := by positivity
    refine div_le_div_of_nonneg_right ?_ hpos.le
    exact (div_le_div_of_nonneg_right h1 hpos2.le).trans hJ1

/-! ### Counting homomorphisms -/

open Classical in
/-- Homomorphisms from an edge: ordered pairs of adjacent vertices. -/
theorem card_hom_edge :
    Nat.card {f : Fin 2 → V // ∀ ⦃a b : Fin 2⦄, (SimpleGraph.completeGraph (Fin 2)).Adj a b →
      G.Adj (f a) (f b)} = ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_equiv (finTwoArrowEquiv V) _
    (fun p : V × V => if G.Adj p.1 p.2 then (1 : ℕ) else 0) (fun f => ?_), Fintype.sum_prod_type]
  have hiff : (∀ ⦃a b : Fin 2⦄, (SimpleGraph.completeGraph (Fin 2)).Adj a b → G.Adj (f a) (f b)) ↔
      G.Adj (f 0) (f 1) := by
    constructor
    · intro h
      exact h (a := 0) (b := 1) (by simp)
    · intro h a b hab
      fin_cases a <;> fin_cases b
      · simp at hab
      · exact h
      · exact h.symm
      · simp at hab
  show (if (∀ ⦃a b : Fin 2⦄, (SimpleGraph.completeGraph (Fin 2)).Adj a b → G.Adj (f a) (f b)) then 1 else 0) =
    if G.Adj (f 0) (f 1) then (1 : ℕ) else 0
  rw [if_congr hiff rfl rfl]

open Classical in
/-- Homomorphisms from `K_{s,t}`: an `s`-tuple of vertices and `t` common neighbours. -/
theorem card_hom_bip (s t : ℕ) :
    Nat.card {f : Fin s ⊕ Fin t → V // ∀ ⦃a b : Fin s ⊕ Fin t⦄,
      (completeBipartiteGraph (Fin s) (Fin t)).Adj a b → G.Adj (f a) (f b)} =
      ∑ φ : Fin s → V, codeg G φ ^ t := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin s) (Fin t) V) _
    (fun p : (Fin s → V) × (Fin t → V) => if ∀ i j, G.Adj (p.1 i) (p.2 j) then (1 : ℕ) else 0)
    (fun f => ?_), Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun g _ => ?_
    show ∑ h : Fin t → V, (if ∀ i j, G.Adj (g i) (h j) then (1 : ℕ) else 0) = codeg G g ^ t
    unfold codeg
    rw [← Finset.card_filter, ← Fintype.card_piFinset_const]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hh j i
      exact hh i j
    · intro hh i j
      exact hh j i
  · have hiff : (∀ ⦃a b : Fin s ⊕ Fin t⦄, (completeBipartiteGraph (Fin s) (Fin t)).Adj a b →
        G.Adj (f a) (f b)) ↔ ∀ i j, G.Adj (f (Sum.inl i)) (f (Sum.inr j)) := by
      constructor
      · intro h i j
        exact h (a := Sum.inl i) (b := Sum.inr j) (by simp)
      · intro h a b hab
        rcases a with i | j <;> rcases b with i' | j'
        · simp at hab
        · exact h i j'
        · exact (h i' j).symm
        · simp at hab
    show (if (∀ ⦃a b : Fin s ⊕ Fin t⦄, (completeBipartiteGraph (Fin s) (Fin t)).Adj a b →
        G.Adj (f a) (f b)) then 1 else 0) =
      if ∀ i j, G.Adj (f (Sum.inl i)) (f (Sum.inr j)) then (1 : ℕ) else 0
    rw [if_congr hiff rfl rfl]

theorem card_edges (s t : ℕ) :
    Nat.card (completeBipartiteGraph (Fin s) (Fin t)).edgeSet = s * t := by
  rw [Nat.card_coe_set_eq, Set.ncard, SimpleGraph.encard_edgeSet_completeBipartiteGraph]
  simp

end SidAux

open SidAux in
theorem solution (s t : ℕ) {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    SidorenkoFor (completeBipartiteGraph (Fin s) (Fin t)) G := by
  unfold SidorenkoFor homDensity
  rw [card_hom_edge, card_hom_bip, card_edges, ge_iff_le]
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have h := core G hn s t
  simpa using h


